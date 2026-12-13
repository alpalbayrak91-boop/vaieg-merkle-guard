# Contributing to vaieg-merkle-guard

Thank you for your interest in contributing to `vaieg-merkle-guard`.

## Local Verification Before Opening a Pull Request

1. Run the full Python and Node WebCrypto parity test suite under strict optimization and warning flags:
   ```bash
   python3 -O -W error -m unittest discover -s tests -v
   ```
2. If you modify Lean 4 files under `lean/`, verify them with `lean` and confirm zero `sorryAx` or custom axioms.
3. Keep changes focused, deterministic, and dependency-free (standard Node.js `>=18.20.0` WebCrypto and Python 3 stdlib).

## Pull Request Guidelines

- Keep each pull request scoped to a single bug fix, proof improvement, or feature.
- Include regression tests for every bug fix (Verifier-First: reproduce failure before patching).
- Do not commit secrets, environment files, or untracked temporary build artifacts.
- All contributions are licensed under the MIT License (`LICENSE`).
