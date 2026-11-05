"""Run from repo root with Julia on PATH and a writable Julia depot if needed."""
import subprocess
import time
from pathlib import Path
import os
base = Path('experiments/L5')
project = str(Path.home() / 'Groups/bc')
for name, direct in [('S3',False),('S4',False),('C2xS3',False),('S3',True),('S4',True),('C2xS3',True),('S3-table',False)]:
    stem = name + ('-direct' if direct else '')
    cmd = ['julia', '--project='+project, 'scripts/julia/certify.jl', str(base/(name+'.group')), '2', str(base/(stem+'.cert'))]
    if direct:
        cmd += ['--direct']
    start = time.monotonic()
    result = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = '$ '+' '.join(cmd)+'\n'+result.stdout+f'EXIT={result.returncode} WALL={time.monotonic()-start:.2f}s\n'
    (base/(stem+'.log')).write_text(log)
    print(log, flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
