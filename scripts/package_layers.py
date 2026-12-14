#!/usr/bin/env python3
"""Package the self-contained source of the paper on pumping."""
from pathlib import Path
from zipfile import ZIP_STORED, ZipFile, ZipInfo

paper = Path(__file__).resolve().parents[1] / "paper"
source = paper / "layers.tex"
notes = """Pumping normal inhabitants of implicational ticket entailment
TLCA 2 project, 14 December 2026

The source includes all references and formulas. Use Tectonic 0.17.0
with the standard bundle. The first run may fetch TeX resources.
In the extracted directory run

RAYON_NUM_THREADS=1 SOURCE_DATE_EPOCH=1797206400 tectonic --untrusted -Z deterministic-mode layers.tex

The formal results in Section 11 refer to the companion Lean project
TLCA-2-ticket-entailment at commit
3f42d2448e10040ec35b9c3b33f30b7317877463.
The proof revision is separate from this LaTeX archive.
"""
with ZipFile(paper / "layers-source.zip", "w", ZIP_STORED) as archive:
    for name, data in [(source.name, source.read_bytes()), ("README.txt", notes.encode())]:
        entry = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
        entry.create_system = 3
        entry.external_attr = 0o100644 << 16
        archive.writestr(entry, data)
