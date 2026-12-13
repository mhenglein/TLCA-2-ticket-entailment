#!/usr/bin/env python3
"""Build the self-contained, reproducible LaTeX source archive."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_STORED

paper = Path(__file__).resolve().parents[1] / "paper"
source = paper / "ticket-entailment.tex"
notes = """Deciding implicational ticket entailment in Lean 4
TLCA 2 project

The LaTeX source includes all references and tables. In this directory,
use Tectonic 0.17.0 with its standard bundle. On first use Tectonic may
download TeX resources. To reproduce the PDF run

SOURCE_DATE_EPOCH=1797120000 tectonic --untrusted -Z deterministic-mode ticket-entailment.tex

The Lean proofs, verification records and PDF are at
https://github.com/mhenglein/TLCA-2-ticket-entailment
"""
with ZipFile(paper / "ticket-entailment-source.zip", "w", ZIP_STORED) as archive:
    for name, data in [(source.name, source.read_bytes()), ("README.txt", notes.encode())]:
        entry = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
        entry.create_system = 3
        entry.external_attr = 0o100644 << 16
        archive.writestr(entry, data)
