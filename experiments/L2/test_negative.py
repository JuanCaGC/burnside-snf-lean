"""Run from repo root. Negative fixtures are temporary; retain one Lean source."""
from pathlib import Path
import subprocess
import tempfile

source = Path('experiments/L2/OracleSpike.lean').read_text()
for name, command, fragment in [
    ('missing', '#run_oracle "snfcert-intentionally-missing-program"', 'could not execute external process'),
    ('failure', '''#run_oracle "python3" "-c" "import sys; print('intentional oracle failure', file=sys.stderr); sys.exit(7)"''', "exited 7"),
]:
    with tempfile.TemporaryDirectory(prefix='snfcert-negative-') as tmp:
        p = Path(tmp) / 'Negative.lean'
        p.write_text(source+'\n'+command+'\n')
        result = subprocess.run(['lake','env','lean',str(p)],capture_output=True,text=True)
        output=result.stdout+result.stderr
        Path(f'experiments/L2/lean-{name}.log').write_text(output)
        assert result.returncode != 0 and fragment in output, output
        print(f'{name}: expected failure exit={result.returncode}, found {fragment!r}')
