#!/usr/bin/env python3
"""C10 Q3: compare the pre-split SNFCert/BC/Stage/S4.lean (e261bba) with the 7 files of the split.
usage: git show e261bba:SNFCert/BC/Stage/S4.lean > /tmp/old_S4.lean
       python3 -I docs/reports/C10_data/compare_stage.py /tmp/old_S4.lean SNFCert/BC/Stage/S4.lean SNFCert/BC/Stage/S4Parts/*.lean
Splits each file at column-0 `theorem|def|lemma|abbrev|instance`, strips comments, normalises whitespace, compares by name."""
import re, sys

def decls(txt):
    parts = re.split(r'\n(?=(?:theorem|def|lemma|abbrev|instance) )', txt)
    d = {}
    for p in parts[1:]:
        m = re.match(r'(theorem|def|lemma|abbrev|instance) (\w+)', p)
        if m:
            body = re.sub(r'\s+', ' ', re.sub(r'\n(end [\w.]+)\s*$', '', p.rstrip()))
            d.setdefault(m.group(2), []).append(body)
    return d

def load(files):
    d = {}
    for f in files:
        t = open(f).read()
        t = re.sub(r'/-.*?-/', '', t, flags=re.S)
        t = re.sub(r'--[^\n]*', '', t)
        # the trailing `end NS` of a part is not part of the last declaration
        t = re.sub(r'\n\s*end [\w.]+\s*', '\n', t)
        for k, v in decls(t).items():
            d.setdefault(k, []).extend(v)
    return d

old, new = load(sys.argv[1:2]), load(sys.argv[2:])
th = [k for k in old if old[k][0].startswith('theorem')]
print('declarations old/new:', len(old), len(new), '| same names:', set(old) == set(new),
      '| duplicated names in new:', [k for k in new if len(new[k]) > 1])
print('theorems:', len(th), '| identical (statement+proof):', sum(old[k] == new.get(k) for k in th))
dfs = [k for k in old if k not in th]
print('defs:', len(dfs), '| identical:', sum(old[k] == new.get(k) for k in dfs))
print('namespaces:', sorted({n for f in sys.argv[1:] for n in re.findall(r'^namespace ([\w.]+)', open(f).read(), re.M)}))
