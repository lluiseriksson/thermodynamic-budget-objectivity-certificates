"""Build deterministic SHA-256 manifest for Paper 84."""

from __future__ import annotations

import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INCLUDE_GLOBS = [
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/ThermoObjectivityCert.lean",
    "src/__init__.py",
    "src/thermo_objectivity_verifier.py",
    "scripts/generate_certificates.py",
    "scripts/generate_figures.py",
    "scripts/build_manifest.py",
    "tests/test_verifier.py",
    "certificates/*.json",
    "figures/*.png",
    "paper/main.tex",
    "paper/main.pdf",
    "README.md",
]


def main() -> None:
    files: list[Path] = []
    for pat in INCLUDE_GLOBS:
        files.extend(sorted(ROOT.glob(pat)))
    seen: set[Path] = set()
    lines: list[str] = []
    for f in sorted(files, key=lambda p: p.relative_to(ROOT).as_posix()):
        if f in seen or not f.is_file():
            continue
        seen.add(f)
        h = hashlib.sha256(f.read_bytes()).hexdigest()
        lines.append(f"{h}  {f.relative_to(ROOT).as_posix()}")
    out = ROOT / "MANIFEST.sha256"
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {out} ({len(lines)} files)")


if __name__ == "__main__":
    main()
