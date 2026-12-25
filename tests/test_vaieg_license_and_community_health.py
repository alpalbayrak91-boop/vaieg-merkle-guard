import ast
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent

COMMUNITY_FILES = (
    "LICENSE",
    "CODE_OF_CONDUCT.md",
    "CONTRIBUTING.md",
    "SECURITY.md",
    ".github/ISSUE_TEMPLATE/bug_report.md",
    ".github/PULL_REQUEST_TEMPLATE.md",
)


class TestVaiegLicenseAndCommunityHealth(unittest.TestCase):
    def test_01_license_matches_canonical_github_mit_format(self) -> None:
        lic = (REPO_ROOT / "LICENSE").read_text(encoding="utf-8")
        lines = lic.splitlines()
        self.assertGreaterEqual(len(lines), 15)
        self.assertEqual(lines[0], "MIT License")
        self.assertEqual(lines[1], "")
        self.assertTrue(
            lines[2].startswith("Copyright (c) 2026 "),
            f"Expected Copyright line on line 3 (GitHub Licensee MIT format), got: {lines[2]!r}",
        )
        self.assertNotIn("SPDX-License-Identifier", lic)
        self.assertIn("Permission is hereby granted, free of charge", lic)
        self.assertIn('THE SOFTWARE IS PROVIDED "AS IS"', lic)

    def test_02_community_health_files_exist_and_zero_chr36(self) -> None:
        for rel in COMMUNITY_FILES:
            p = REPO_ROOT / rel
            self.assertTrue(p.is_file(), f"Missing community health file: {rel}")
            raw = p.read_text(encoding="utf-8")
            self.assertGreater(len(raw.strip()), 80, f"File too short: {rel}")
            self.assertNotIn(chr(36), raw, f"Forbidden ASCII-36 in {rel}")

    def test_03_test_module_hygiene_zero_assert_zero_float_zero_chr36(self) -> None:
        src = Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        floats = [
            n for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, float)
        ]
        self.assertEqual(len(asserts), 0)
        self.assertEqual(len(floats), 0)


    def test_04_src_python_modules_have_zero_runtime_asserts(self) -> None:
        src_files = sorted((REPO_ROOT / "src").glob("*.py"))
        self.assertGreaterEqual(len(src_files), 2)
        for path in src_files:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            assert_lines = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(
                assert_lines,
                [],
                f"Runtime assert statements stripped under python -O found in {path.name}: lines {assert_lines}",
            )


if __name__ == "__main__":
    unittest.main()
