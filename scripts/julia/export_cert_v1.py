#!/usr/bin/env python3
"""CERT 1 adapter; retain the existing exporter unchanged. Usage: IN OUT.lean."""
from pathlib import Path
import subprocess
import sys
import tempfile


def export(src, dst):
    text = Path(src).read_text()
    if not text.startswith('CERT 1\n'):
        raise ValueError('expected CERT 1 header')
    exporter = Path(__file__).resolve().parents[1] / 'export_snf.py'
    with tempfile.TemporaryDirectory(prefix='snfcert-v1-') as tmp:
        legacy = Path(tmp) / Path(src).name
        legacy.write_text(text.removeprefix('CERT 1\n'))
        subprocess.run([sys.executable, str(exporter), str(legacy), str(dst)], check=True)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: export_cert_v1.py IN.cert OUT.lean')
    export(*sys.argv[1:])
