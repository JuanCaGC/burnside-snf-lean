#!/usr/bin/env python3
"""Check that every Lean name cited in paper/writeup.tex as \\lean{SNFCert.…} exists in the sources.

Usage:  python3 -I scripts/check_tex_names.py [paper/writeup.tex]

Heuristic (no Lean needed): scans SNFCert/**/*.lean for `theorem|def|abbrev|structure|instance|lemma|inductive|class`
declarations, tracking `namespace`/`section`/`end`, and compares the fully qualified names.  A cited name that is a
module (e.g. SNFCert.Instances -> SNFCert/Instances.lean) also counts.  Structure fields and names introduced by
`open … in` are NOT tracked: an "unresolved" line is a reason to look, not proof of an error.  Exit code 1 if any
name is unresolved.  Untrusted helper: it only protects the text, not the Lean development.
"""
import glob, os, re, sys

DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*'
                  r'(theorem|def|abbrev|structure|instance|lemma|inductive|class)\s+([^\s:({\[]+)')

def declared():
    names = set()
    for f in glob.glob('SNFCert/**/*.lean', recursive=True):
        ns, stack = [], []
        for line in open(f, encoding='utf8'):
            m = re.match(r'^namespace\s+(\S+)', line)
            if m:
                ns.append(m.group(1)); stack.append('ns'); continue
            if re.match(r'^section\b', line):
                stack.append('sec'); continue
            if re.match(r'^end\b', line):
                if stack and stack.pop() == 'ns':
                    ns.pop()
                continue
            m = DECL.match(line)
            if m:
                full = '.'.join(ns + [m.group(2)])
                if '_root_.' in full:          # `theorem _root_.A.B` declares A.B whatever the namespace
                    full = full.split('_root_.', 1)[1]
                names.add(full)
    return names

def is_module(name):
    if name.endswith('.lean'):
        return os.path.exists(name)
    p = name.replace('.', '/')
    return os.path.exists(p + '.lean') or os.path.isdir(p)

def main():
    path = sys.argv[1] if len(sys.argv) > 1 else 'paper/writeup.tex'
    tex = open(path, encoding='utf8').read()
    cited = sorted(set(re.findall(r'\\lean\{(SNFCert\.[^}\s]*)', tex)))
    names = declared()
    bad = [c for c in cited if c.replace('\\_', '_') not in names and not is_module(c.replace('\\_', '_'))]
    print(f'{len(cited)} cited SNFCert names, {len(bad)} unresolved')
    for b in bad:
        print('  unresolved:', b)
    sys.exit(1 if bad else 0)

main()
