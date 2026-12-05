// SPDX-License-Identifier: MIT
// Live Multi-Forge Artifact & Provenance Harvester + Tiered Merkle JSON-LD Publisher
// Fetches latest 5 artifacts each from GitHub, GitLab, Zenodo, and arXiv (20 chains = 60 leaves),
// computes WebCrypto SHA-256 hashes, signs tier roots via WebCrypto Ed25519, publishes JSON-LD,
// runs Companion Verifier + 8-vector Tamper Suite + 200-iter Latency Benchmark.

import fs from "node:fs/promises";
import https from "node:https";
import path from "node:path";
import { createHash } from "node:crypto";
import {
  buildAndPublishTieredJsonLd,
  encodeSuperRootEnvelopePayload,
  encodeTierRootEnvelopePayload,
  generateEdgeGuardKeyPair,
  sha256HexWebCrypto,
} from "../src/vaieg_tiered_jsonld.mjs";
import {
  runAdversarialTamperSuite,
  verifyTieredJsonLdDocument,
} from "../src/vaieg_tiered_verifier.mjs";

const subtle = globalThis.crypto.subtle;
const USER_AGENT = "AlpLab-VAIEG-EdgeGuard/0.2.0";

function nowMs() {
  return globalThis.performance.now();
}

function httpsGetRawBytes(url, acceptHeader = null, redirectsLeft = 6) {
  return new Promise((resolve, reject) => {
    const headers = { "User-Agent": USER_AGENT };
    if (acceptHeader) {
      headers.Accept = acceptHeader;
    }
    const req = https.get(url, { headers, timeout: 15000 }, (res) => {
      const status = res.statusCode || 0;
      if ([301, 302, 303, 307, 308].includes(status) && res.headers.location) {
        res.resume();
        if (redirectsLeft <= 0) {
          reject(new Error("Too many redirects for " + url));
          return;
        }
        const nextUrl = new URL(res.headers.location, url).toString();
        resolve(httpsGetRawBytes(nextUrl, acceptHeader, redirectsLeft - 1));
        return;
      }
      if (status < 200 || status >= 300) {
        res.resume();
        reject(new Error("HTTP " + String(status) + " for " + url));
        return;
      }
      const chunks = [];
      res.on("data", (c) => chunks.push(c));
      res.on("end", () => {
        const buf = Buffer.concat(chunks);
        resolve({
          bytes: new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength),
          contentType: String(res.headers["content-type"] || "application/octet-stream"),
          etag: String(res.headers.etag || ""),
          finalUrl: url,
          lastModified: String(res.headers["last-modified"] || ""),
        });
      });
      res.on("error", reject);
    });
    req.on("timeout", () => {
      req.destroy(new Error("Timeout fetching " + url));
    });
    req.on("error", reject);
  });
}

async function fetchBytesWithTiming(url, acceptHeader = null) {
  const t0 = nowMs();
  const raw = await httpsGetRawBytes(url, acceptHeader);
  const fetchMs = nowMs() - t0;
  const tHash = nowMs();
  const sha256 = await sha256HexWebCrypto(raw.bytes);
  const hashMs = nowMs() - tHash;
  return {
    ...raw,
    fetchMs,
    hashMs,
    sha256,
    size: raw.bytes.byteLength,
  };
}

async function fetchJsonWithDigest(url, acceptHeader = "application/json") {
  const raw = await fetchBytesWithTiming(url, acceptHeader);
  const text = new TextDecoder().decode(raw.bytes);
  return {
    ...raw,
    json: JSON.parse(text),
  };
}

function percentile(sortedArr, p) {
  if (sortedArr.length === 0) return 0;
  const idx = Math.min(sortedArr.length - 1, Math.max(0, Math.floor((p / 100) * sortedArr.length)));
  return sortedArr[idx];
}

async function harvestGitHub5() {
  const t0 = nowMs();
  const relUrl = "https://api.github.com/repos/sigstore/cosign/releases?per_page=5";
  const relResp = await fetchJsonWithDigest(relUrl, "application/vnd.github+json");
  const releases = relResp.json.slice(0, 5);

  const rows = await Promise.all(
    releases.map(async (rel) => {
      const tag = rel.tag_name;
      const commitApiUrl =
        "https://api.github.com/repos/sigstore/cosign/commits/" + encodeURIComponent(tag);
      const srcTarUrl =
        "https://codeload.github.com/sigstore/cosign/tar.gz/refs/tags/" + encodeURIComponent(tag);

      const assets = Array.isArray(rel.assets) ? rel.assets : [];
      const buildAsset =
        assets.find(
          (a) =>
            (a.name.endsWith("checksums.txt") ||
              a.name.endsWith(".spdx.json") ||
              a.name.endsWith("-keyless.pem")) &&
            a.size > 0 &&
            a.size <= 5_000_000
        ) || assets.find((a) => a.size > 0 && a.size <= 15_000_000);

      const provAsset =
        assets.find(
          (a) =>
            a.name !== buildAsset.name &&
            (a.name.endsWith(".sigstore.json") ||
              a.name.endsWith("-keyless.pem") ||
              a.name.endsWith("-keyless.sig")) &&
            a.size > 0 &&
            a.size <= 5_000_000
        ) || buildAsset;

      const pkgAsset =
        assets.find(
          (a) =>
            a.name !== buildAsset.name &&
            a.name !== provAsset.name &&
            (a.name.endsWith(".aarch64.rpm") ||
              a.name.endsWith(".sigstore.json") ||
              a.name.endsWith("-keyless.sig")) &&
            a.size > 0 &&
            a.size <= 16_000_000
        ) || provAsset;

      const [commitResp, srcTar, buildBin, provBin, pkgBin, singleRelProv] = await Promise.all([
        fetchJsonWithDigest(commitApiUrl, "application/vnd.github+json"),
        fetchBytesWithTiming(srcTarUrl),
        fetchBytesWithTiming(buildAsset.browser_download_url),
        fetchBytesWithTiming(provAsset.browser_download_url),
        fetchBytesWithTiming(pkgAsset.browser_download_url),
        fetchBytesWithTiming(rel.url, "application/vnd.github+json"),
      ]);

      const commitSha = commitResp.json.sha;
      const buildMatched = buildAsset.digest === "sha256:" + buildBin.sha256;
      const pkgMatched = pkgAsset.digest === "sha256:" + pkgBin.sha256;
      const validTime = rel.published_at || commitResp.json.commit.committer.date;

      return {
        crossChecks: (buildMatched ? 1 : 0) + (pkgMatched ? 1 : 0),
        t1: {
          artifactId: "gh-cosign-" + tag + "-src",
          binarySha256: srcTar.sha256,
          binarySize: srcTar.size,
          metadata: {
            commitSha,
            forge: "github",
            repo: "sigstore/cosign",
            role: "source_tarball",
            tag,
            treeSha: commitResp.json.commit.tree.sha,
            verifiedCommit: Boolean(
              commitResp.json.commit.verification && commitResp.json.commit.verification.verified
            ),
          },
          platform: "github",
          provenanceSha256: commitResp.sha256,
          provenanceUri: commitApiUrl,
          uri: srcTarUrl,
          validTime,
        },
        t2: {
          artifactId: "gh-cosign-" + tag + "-build",
          binarySha256: buildBin.sha256,
          binarySize: buildBin.size,
          metadata: {
            assetId: buildAsset.id,
            assetName: buildAsset.name,
            commitSha,
            forge: "github",
            githubReportedDigestMatched: buildMatched,
            provenanceAssetName: provAsset.name,
            repo: "sigstore/cosign",
            role: "build_artifact",
            tag,
          },
          platform: "github",
          provenanceSha256: provBin.sha256,
          provenanceUri: provAsset.browser_download_url,
          uri: buildAsset.browser_download_url,
          validTime,
        },
        t3: {
          artifactId: "gh-cosign-" + tag + "-pkg",
          binarySha256: pkgBin.sha256,
          binarySize: pkgBin.size,
          metadata: {
            assetId: pkgAsset.id,
            assetName: pkgAsset.name,
            commitSha,
            forge: "github",
            githubReportedDigestMatched: pkgMatched,
            releaseId: rel.id,
            repo: "sigstore/cosign",
            role: "published_package",
            tag,
          },
          platform: "github",
          provenanceSha256: singleRelProv.sha256,
          provenanceUri: rel.url,
          uri: pkgAsset.browser_download_url,
          validTime,
        },
      };
    })
  );

  return {
    elapsedMs: Number((nowMs() - t0).toFixed(2)),
    t1: rows.map((r) => r.t1),
    t2: rows.map((r) => r.t2),
    t3: rows.map((r) => r.t3),
    upstreamDigestCrossChecks: rows.reduce((s, r) => s + r.crossChecks, 0),
  };
}

async function harvestGitLab5() {
  const t0 = nowMs();
  const relListUrl = "https://gitlab.com/api/v4/projects/gitlab-org%2Fcli/releases?per_page=5";
  const relList = await fetchJsonWithDigest(relListUrl);
  const releases = relList.json.slice(0, 5);

  const rows = await Promise.all(
    releases.map(async (rel) => {
      const tag = rel.tag_name;
      const ver = tag.startsWith("v") ? tag.slice(1) : tag;
      const commitId = rel.commit.id;

      const srcArchiveUrl =
        "https://gitlab.com/api/v4/projects/gitlab-org%2Fcli/repository/archive.tar.gz?sha=" +
        encodeURIComponent(tag);
      const commitApiUrl =
        "https://gitlab.com/api/v4/projects/gitlab-org%2Fcli/repository/commits/" +
        encodeURIComponent(commitId);
      const relApiUrl =
        "https://gitlab.com/api/v4/projects/gitlab-org%2Fcli/releases/" +
        encodeURIComponent(tag);

      const links = Array.isArray(rel.assets.links) ? rel.assets.links : [];
      const checksumLink =
        links.find((l) => l.name === "checksums.txt") || {
          name: "checksums.txt",
          url:
            "https://gitlab.com/api/v4/projects/gitlab-org%2Fcli/packages/generic/glab/" +
            encodeURIComponent(ver) +
            "/checksums.txt",
        };
      const buildLink =
        links.find((l) => l.name.endsWith("_linux_amd64.tar.gz")) ||
        links.find((l) => l.name.endsWith("_linux_arm64.apk")) ||
        links.find((l) => l.name !== "checksums.txt" && !l.name.endsWith("_source.tar.gz"));
      const pkgLink =
        links.find((l) => l.name.endsWith("_linux_amd64.rpm")) ||
        links.find((l) => l.name.endsWith("_linux_386.apk")) ||
        links.find(
          (l) =>
            l.name !== buildLink.name &&
            l.name !== "checksums.txt" &&
            !l.name.endsWith("_source.tar.gz")
        );

      const [srcArc, commitProv, checksumProv, buildBin, pkgBin, relProv] = await Promise.all([
        fetchBytesWithTiming(srcArchiveUrl),
        fetchBytesWithTiming(commitApiUrl, "application/json"),
        fetchBytesWithTiming(checksumLink.url),
        fetchBytesWithTiming(buildLink.url),
        fetchBytesWithTiming(pkgLink.url),
        fetchBytesWithTiming(relApiUrl, "application/json"),
      ]);

      const checksumText = new TextDecoder().decode(checksumProv.bytes);
      const buildChecksumVerified = checksumText.toLowerCase().includes(buildBin.sha256);
      const pkgChecksumVerified = checksumText.toLowerCase().includes(pkgBin.sha256);
      const validTime = rel.released_at || rel.created_at;

      return {
        crossChecks: (buildChecksumVerified ? 1 : 0) + (pkgChecksumVerified ? 1 : 0),
        t1: {
          artifactId: "gl-glab-" + tag + "-src",
          binarySha256: srcArc.sha256,
          binarySize: srcArc.size,
          metadata: {
            commitSha: commitId,
            forge: "gitlab",
            project: "gitlab-org/cli",
            role: "source_archive_targz",
            tag,
          },
          platform: "gitlab",
          provenanceSha256: commitProv.sha256,
          provenanceUri: commitApiUrl,
          uri: srcArchiveUrl,
          validTime,
        },
        t2: {
          artifactId: "gl-glab-" + tag + "-build",
          binarySha256: buildBin.sha256,
          binarySize: buildBin.size,
          metadata: {
            assetName: buildLink.name,
            checksumsTxtMatched: buildChecksumVerified,
            commitSha: commitId,
            forge: "gitlab",
            project: "gitlab-org/cli",
            role: "build_binary_tarball",
            tag,
          },
          platform: "gitlab",
          provenanceSha256: checksumProv.sha256,
          provenanceUri: checksumLink.url,
          uri: buildLink.url,
          validTime,
        },
        t3: {
          artifactId: "gl-glab-" + tag + "-pkg",
          binarySha256: pkgBin.sha256,
          binarySize: pkgBin.size,
          metadata: {
            assetName: pkgLink.name,
            checksumsTxtMatched: pkgChecksumVerified,
            commitSha: commitId,
            forge: "gitlab",
            project: "gitlab-org/cli",
            role: "published_registry_package",
            tag,
          },
          platform: "gitlab",
          provenanceSha256: relProv.sha256,
          provenanceUri: relApiUrl,
          uri: pkgLink.url,
          validTime,
        },
      };
    })
  );

  return {
    checksumCrossChecks: rows.reduce((s, r) => s + r.crossChecks, 0),
    elapsedMs: Number((nowMs() - t0).toFixed(2)),
    t1: rows.map((r) => r.t1),
    t2: rows.map((r) => r.t2),
    t3: rows.map((r) => r.t3),
  };
}

async function harvestZenodo5() {
  const t0 = nowMs();
  const searchUrl = "https://zenodo.org/api/records?q=type:software&sort=mostrecent&size=25";
  const searchResp = await fetchJsonWithDigest(searchUrl);
  const allHits = (searchResp.json.hits && searchResp.json.hits.hits) || [];

  const selected = [];
  for (let i = 0; i < allHits.length && selected.length < 5; i += 1) {
    const h = allHits[i];
    const files = Array.isArray(h.files) ? h.files : [];
    const smallFile = files.find(
      (f) => f.size > 0 && f.size <= 8_000_000 && f.links && (f.links.self || f.links.download)
    );
    if (h.doi && smallFile) {
      selected.push({ file: smallFile, hit: h });
    }
  }
  if (selected.length < 5) {
    throw new Error("Expected at least 5 recent Zenodo software records <= 8MB");
  }

  const rows = await Promise.all(
    selected.map(async ({ hit, file }) => {
      const recId = String(hit.id);
      const doi = String(hit.doi);
      const fileUrl = file.links.self || file.links.download;
      const recordApiUrl = "https://zenodo.org/api/records/" + recId;
      const dataciteUrl = "https://api.datacite.org/dois/" + encodeURIComponent(doi);

      const relIds = (hit.metadata && hit.metadata.related_identifiers) || [];
      const ghRel = relIds.find(
        (r) => typeof r.identifier === "string" && r.identifier.includes("github.com/")
      );
      let srcUrl = recordApiUrl;
      if (ghRel) {
        const m = ghRel.identifier.match(/github\.com\/([^/]+)\/([^/]+)\/tree\/([^/?#]+)/);
        if (m) {
          srcUrl =
            "https://api.github.com/repos/" +
            m[1] +
            "/" +
            m[2] +
            "/commits/" +
            encodeURIComponent(m[3]);
        }
      }

      let srcFetched;
      try {
        srcFetched = await fetchBytesWithTiming(srcUrl, "application/json");
      } catch {
        srcUrl = recordApiUrl;
        srcFetched = await fetchBytesWithTiming(recordApiUrl, "application/json");
      }

      const [archiveBin, dataciteProv, jsonLdPkg, cslProv] = await Promise.all([
        fetchBytesWithTiming(fileUrl),
        fetchBytesWithTiming(dataciteUrl, "application/vnd.api+json"),
        fetchBytesWithTiming(recordApiUrl, "application/ld+json"),
        fetchBytesWithTiming(recordApiUrl, "application/vnd.citationstyles.csl+json"),
      ]);

      const computedMd5 = createHash("md5").update(archiveBin.bytes).digest("hex");
      const expectedMd5 = String(file.checksum || "").startsWith("md5:")
        ? String(file.checksum).slice(4).toLowerCase()
        : "";
      const md5Matched = expectedMd5.length > 0 && computedMd5 === expectedMd5;
      const validTime = hit.created || new Date().toISOString();

      return {
        md5Matched: md5Matched ? 1 : 0,
        t1: {
          artifactId: "zenodo-" + recId + "-src",
          binarySha256: srcFetched.sha256,
          binarySize: srcFetched.size,
          metadata: {
            doi,
            forge: "zenodo",
            recordId: recId,
            relatedUpstream: ghRel ? ghRel.identifier : "zenodo-native",
            role: "source_repo_snapshot",
            title: String((hit.metadata && hit.metadata.title) || "").slice(0, 120),
          },
          platform: "zenodo",
          provenanceSha256: dataciteProv.sha256,
          provenanceUri: dataciteUrl,
          uri: srcUrl,
          validTime,
        },
        t2: {
          artifactId: "zenodo-" + recId + "-build",
          binarySha256: archiveBin.sha256,
          binarySize: archiveBin.size,
          metadata: {
            doi,
            fileKey: file.key,
            forge: "zenodo",
            recordId: recId,
            role: "archived_software_bundle",
            zenodoMd5ChecksumMatched: md5Matched,
          },
          platform: "zenodo",
          provenanceSha256: dataciteProv.sha256,
          provenanceUri: dataciteUrl,
          uri: fileUrl,
          validTime,
        },
        t3: {
          artifactId: "zenodo-" + recId + "-pkg",
          binarySha256: jsonLdPkg.sha256,
          binarySize: jsonLdPkg.size,
          metadata: {
            conceptRecId: String(hit.conceptrecid || ""),
            doi,
            forge: "zenodo",
            license: String(
              (hit.metadata && hit.metadata.license && hit.metadata.license.id) || ""
            ),
            recordId: recId,
            role: "doi_published_archival_package",
          },
          platform: "zenodo",
          provenanceSha256: cslProv.sha256,
          provenanceUri: recordApiUrl,
          uri: "https://doi.org/" + doi,
          validTime,
        },
      };
    })
  );

  return {
    elapsedMs: Number((nowMs() - t0).toFixed(2)),
    md5CrossChecks: rows.reduce((s, r) => s + r.md5Matched, 0),
    t1: rows.map((r) => r.t1),
    t2: rows.map((r) => r.t2),
    t3: rows.map((r) => r.t3),
  };
}

function extractXmlTag(entryXml, tag) {
  const open = "<" + tag + ">";
  const close = "</" + tag + ">";
  const i = entryXml.indexOf(open);
  const j = entryXml.indexOf(close);
  if (i === -1 || j === -1 || j <= i) return "";
  return entryXml.slice(i + open.length, j).trim();
}

async function harvestArXiv5() {
  const t0 = nowMs();
  const feedUrl =
    "https://export.arxiv.org/api/query?search_query=cat:cs.CR&sortBy=submittedDate&sortOrder=descending&max_results=5";
  const feedResp = await fetchBytesWithTiming(feedUrl, "application/atom+xml");
  const xml = new TextDecoder().decode(feedResp.bytes);
  const rawEntries = xml.split("<entry>").slice(1, 6);
  if (rawEntries.length < 5) {
    throw new Error("Expected 5 arXiv entries from Atom API");
  }

  const rows = await Promise.all(
    rawEntries.map(async (rawEntry) => {
      const chunk = rawEntry.split("</entry>")[0];
      const idUrl = extractXmlTag(chunk, "id");
      const published = extractXmlTag(chunk, "published");
      const title = extractXmlTag(chunk, "title").split(/\s+/).join(" ").slice(0, 120);
      const fullArxivId = idUrl.split("/abs/")[1].trim();
      const baseArxivId = fullArxivId.replace(/v\d+/, "");

      const eprintSourceUrl = "https://arxiv.org/e-print/" + fullArxivId;
      const pdfBuildUrl = "https://arxiv.org/pdf/" + fullArxivId;
      const atomProvUrl = "https://export.arxiv.org/api/query?id_list=" + fullArxivId;
      const oaiPkgUrl =
        "https://oaipmh.arxiv.org/oai?verb=GetRecord&identifier=oai:arXiv.org:" +
        baseArxivId +
        "&metadataPrefix=arXivRaw";

      const [eprintSrc, pdfBuild, atomProv, oaiPkg] = await Promise.all([
        fetchBytesWithTiming(eprintSourceUrl),
        fetchBytesWithTiming(pdfBuildUrl),
        fetchBytesWithTiming(atomProvUrl, "application/atom+xml"),
        fetchBytesWithTiming(oaiPkgUrl, "application/xml"),
      ]);

      return {
        t1: {
          artifactId: "arxiv-" + fullArxivId + "-src",
          binarySha256: eprintSrc.sha256,
          binarySize: eprintSrc.size,
          metadata: {
            arxivId: fullArxivId,
            contentType: eprintSrc.contentType,
            forge: "arxiv",
            primaryCategory: "cs.CR",
            role: "eprint_source_bundle",
            title,
          },
          platform: "arxiv",
          provenanceSha256: atomProv.sha256,
          provenanceUri: atomProvUrl,
          uri: eprintSourceUrl,
          validTime: published,
        },
        t2: {
          artifactId: "arxiv-" + fullArxivId + "-pdf",
          binarySha256: pdfBuild.sha256,
          binarySize: pdfBuild.size,
          metadata: {
            arxivId: fullArxivId,
            etag: pdfBuild.etag,
            forge: "arxiv",
            lastModified: pdfBuild.lastModified,
            role: "compiled_pdf_artifact",
            title,
          },
          platform: "arxiv",
          provenanceSha256: atomProv.sha256,
          provenanceUri: atomProvUrl,
          uri: pdfBuildUrl,
          validTime: published,
        },
        t3: {
          artifactId: "arxiv-" + fullArxivId + "-oai-pkg",
          binarySha256: oaiPkg.sha256,
          binarySize: oaiPkg.size,
          metadata: {
            arxivId: fullArxivId,
            baseArxivId,
            forge: "arxiv",
            oaiIdentifier: "oai:arXiv.org:" + baseArxivId,
            role: "oai_pmh_published_archival_record",
            title,
          },
          platform: "arxiv",
          provenanceSha256: atomProv.sha256,
          provenanceUri: atomProvUrl,
          uri: oaiPkgUrl,
          validTime: published,
        },
      };
    })
  );

  return {
    elapsedMs: Number((nowMs() - t0).toFixed(2)),
    t1: rows.map((r) => r.t1),
    t2: rows.map((r) => r.t2),
    t3: rows.map((r) => r.t3),
  };
}

async function benchmarkWebCryptoEd25519Distribution(keyPair, jsonLdDoc, iterations = 200) {
  const signSamplesMs = [];
  const verifySamplesMs = [];
  const tier1Payload = encodeTierRootEnvelopePayload(jsonLdDoc.signedTierRoots.TIER1_SOURCE_REPO);
  const superPayload = encodeSuperRootEnvelopePayload(jsonLdDoc.signedSuperRoot);

  for (let i = 0; i < iterations; i += 1) {
    const payload = i % 2 === 0 ? tier1Payload : superPayload;
    const ts0 = nowMs();
    const sigBuf = await subtle.sign({ name: "Ed25519" }, keyPair.privateKey, payload);
    signSamplesMs.push(nowMs() - ts0);

    const tv0 = nowMs();
    const ok = await subtle.verify({ name: "Ed25519" }, keyPair.publicKey, sigBuf, payload);
    verifySamplesMs.push(nowMs() - tv0);
    if (!ok) {
      throw new Error("Unexpected WebCrypto Ed25519 benchmark verify failure");
    }
  }
  signSamplesMs.sort((a, b) => a - b);
  verifySamplesMs.sort((a, b) => a - b);
  const mean = (arr) => arr.reduce((s, x) => s + x, 0) / arr.length;

  return {
    iterations,
    signMs: {
      mean: Number(mean(signSamplesMs).toFixed(4)),
      p50: Number(percentile(signSamplesMs, 50).toFixed(4)),
      p95: Number(percentile(signSamplesMs, 95).toFixed(4)),
      p99: Number(percentile(signSamplesMs, 99).toFixed(4)),
    },
    verifyMs: {
      mean: Number(mean(verifySamplesMs).toFixed(4)),
      p50: Number(percentile(verifySamplesMs, 50).toFixed(4)),
      p95: Number(percentile(verifySamplesMs, 95).toFixed(4)),
      p99: Number(percentile(verifySamplesMs, 99).toFixed(4)),
    },
  };
}

async function main() {
  const outDir = path.resolve(process.argv[2] || "./reports");
  await fs.mkdir(outDir, { recursive: true });

  const tHarvestStart = nowMs();
  const [gh, gl, zen, arx] = await Promise.all([
    harvestGitHub5(),
    harvestGitLab5(),
    harvestZenodo5(),
    harvestArXiv5(),
  ]);
  const totalHarvestMs = Number((nowMs() - tHarvestStart).toFixed(2));

  const tier1SourceEntries = [...gh.t1, ...gl.t1, ...zen.t1, ...arx.t1];
  const tier2BuildEntries = [...gh.t2, ...gl.t2, ...zen.t2, ...arx.t2];
  const tier3PackageEntries = [...gh.t3, ...gl.t3, ...zen.t3, ...arx.t3];

  const totalBinaryBytesHashed = [...tier1SourceEntries, ...tier2BuildEntries, ...tier3PackageEntries]
    .reduce((acc, item) => acc + item.binarySize, 0);

  const harvestTelemetry = {
    arxivElapsedMs: arx.elapsedMs,
    githubElapsedMs: gh.elapsedMs,
    githubUpstreamDigestCrossChecks: gh.upstreamDigestCrossChecks,
    gitlabChecksumTxtCrossChecks: gl.checksumCrossChecks,
    gitlabElapsedMs: gl.elapsedMs,
    parallelWallClockHarvestMs: totalHarvestMs,
    totalBinaryBytesHashed,
    zenodoElapsedMs: zen.elapsedMs,
    zenodoMd5CrossChecks: zen.md5CrossChecks,
  };

  const keyPair = await generateEdgeGuardKeyPair();
  const { jsonLdDocument, buildMetrics } = await buildAndPublishTieredJsonLd({
    chainId: "alplab-vaieg-multiforge-20261205-0cc075",
    createdAtIso: new Date().toISOString(),
    epoch: 20261205,
    harvestTelemetry,
    keyPair,
    signerId: "did:web:alplab.dev#vaieg-edge-guard-ed25519-0cc075",
    tier1SourceEntries,
    tier2BuildEntries,
    tier3PackageEntries,
  });

  const companionVerifyReport = await verifyTieredJsonLdDocument(jsonLdDocument);
  if (!companionVerifyReport.ok) {
    throw new Error(
      "Companion Verifier failed on freshly published JSON-LD: " +
        JSON.stringify(companionVerifyReport.errors)
    );
  }

  const tamperReport = await runAdversarialTamperSuite(jsonLdDocument);
  if (!tamperReport.allAttacksBlocked) {
    throw new Error("Adversarial tamper suite did not block 100% of attacks");
  }

  const ed25519Microbench = await benchmarkWebCryptoEd25519Distribution(
    keyPair,
    jsonLdDocument,
    200
  );

  const jsonLdPath = path.join(outDir, "vaieg_multi_forge_provenance.jsonld");
  const quantPath = path.join(outDir, "vaieg_quantitative_assessment.json");

  const jsonLdFormatted = JSON.stringify(jsonLdDocument, null, 2) + "\n";
  await fs.writeFile(jsonLdPath, jsonLdFormatted, "utf8");
  const jsonLdSha256 = await sha256HexWebCrypto(new TextEncoder().encode(jsonLdFormatted));

  const quantitativeSummary = {
    adversarialTamperSuite: tamperReport,
    buildAndSignMetrics: buildMetrics,
    companionVerifierReport: companionVerifyReport,
    ed25519WebCryptoMicrobench200: ed25519Microbench,
    harvestTelemetry,
    jsonLdDocumentBytes: Buffer.byteLength(jsonLdFormatted, "utf8"),
    jsonLdDocumentSha256: jsonLdSha256,
    packageCode: "HIBRIT-KESIF-202612051636-0CC075",
    runtimeCostUsd: 0.0,
    tierRoots: {
      superRoot: jsonLdDocument.signedSuperRoot.superRoot,
      tier1SourceRepo: jsonLdDocument.signedTierRoots.TIER1_SOURCE_REPO.merkleRoot,
      tier2BuildArtifact: jsonLdDocument.signedTierRoots.TIER2_BUILD_ARTIFACT.merkleRoot,
      tier3PublishedPackage: jsonLdDocument.signedTierRoots.TIER3_PUBLISHED_PACKAGE.merkleRoot,
    },
    verificationSuccessSummary: {
      adversarialRejectionRate: tamperReport.blockedCount / tamperReport.totalAttacks,
      benignArtifactPassRate:
        companionVerifyReport.proofStats.validInclusionProofs /
        companionVerifyReport.proofStats.totalArtifactsChecked,
      signedRootsVerifiedCount: 4,
      vaiegPropertiesAllPassed:
        companionVerifyReport.vaiegProperties.transparency.ok &&
        companionVerifyReport.vaiegProperties.validity.ok &&
        companionVerifyReport.vaiegProperties.separation.ok,
    },
  };

  await fs.writeFile(quantPath, JSON.stringify(quantitativeSummary, null, 2) + "\n", "utf8");
  process.stdout.write(JSON.stringify(quantitativeSummary, null, 2) + "\n");
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
