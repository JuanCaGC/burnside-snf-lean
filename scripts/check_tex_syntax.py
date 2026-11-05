#!/usr/bin/env python3
"""Poor man's LaTeX sanity check when no TeX distribution is installed (untrusted helper).

Usage:  python3 -I scripts/check_tex_syntax.py [paper/writeup.tex]

Checks, ignoring comments (unescaped %) and verbatim-like arguments:
  * braces balance (counting only unescaped { and });
  * \\begin{X} / \\end{X} nest properly;
  * every \\cite{k} / \\ref{k} / \\label{k} / \\bibitem{k} is consistent (missing labels / keys reported);
  * math dollar signs ($) come in pairs per paragraph (a blank line must not occur inside $...$);
  * non-ASCII characters are listed (pdflatex with utf8 inputenc accepts the usual accents but not e.g. U+2223).
It does NOT compile anything: a clean result is necessary, not sufficient.  Exit code 1 on any problem.
"""
import re, sys

path = sys.argv[1] if len(sys.argv) > 1 else 'paper/writeup.tex'
src = open(path, encoding='utf8').read()
problems = []

def strip_comment(line):
    out, i = [], 0
    while i < len(line):
        c = line[i]
        if c == '\\' and i + 1 < len(line):
            out.append(line[i:i + 2]); i += 2; continue
        if c == '%':
            break
        out.append(c); i += 1
    return ''.join(out)

lines = [strip_comment(l) for l in src.split('\n')]
text = '\n'.join(lines)

# 1. braces
depth, line_no = 0, 1
for ch_i, ch in enumerate(text):
    if ch == '\n':
        line_no += 1
    prev = text[ch_i - 1] if ch_i else ''
    if prev == '\\':
        continue
    if ch == '{':
        depth += 1
    elif ch == '}':
        depth -= 1
        if depth < 0:
            problems.append(f'line {line_no}: unmatched }}'); depth = 0
if depth != 0:
    problems.append(f'braces: {depth} unclosed {{ at end of file')

# 2. environments
stack = []
for m in re.finditer(r'\\(begin|end)\{([^}]*)\}', text):
    ln = text.count('\n', 0, m.start()) + 1
    if m.group(1) == 'begin':
        stack.append((m.group(2), ln))
    else:
        if not stack or stack[-1][0] != m.group(2):
            problems.append(f'line {ln}: \\end{{{m.group(2)}}} does not match {stack[-1] if stack else "nothing"}')
        else:
            stack.pop()
for e, ln in stack:
    problems.append(f'line {ln}: \\begin{{{e}}} never closed')

# 3. labels / refs / cites
labels = set(re.findall(r'\\label\{([^}]*)\}', text))
for r in re.findall(r'\\(?:ref|eqref)\{([^}]*)\}', text):
    if r not in labels:
        problems.append(f'\\ref to undefined label {r}')
bib = set(re.findall(r'\\bibitem\{([^}]*)\}', text))
for c in re.findall(r'\\cite\{([^}]*)\}', text):
    for k in c.split(','):
        if k.strip() not in bib:
            problems.append(f'\\cite to missing bibitem {k.strip()}')

# 4. dollars per paragraph (ignore \$ and \detokenize arguments that contain $: none expected)
for para in re.split(r'\n\s*\n', text):
    n = len(re.findall(r'(?<!\\)\$', para))
    if n % 2:
        first = para.strip().split('\n')[0][:70]
        problems.append(f'odd number of $ in paragraph starting: {first!r}')

# 5. non-ASCII
for i, l in enumerate(lines, 1):
    bad = sorted({c for c in l if ord(c) > 127})
    if bad:
        print(f'note: line {i}: non-ASCII {"".join(bad)} (check it is covered by T1/utf8)')

todos = len(re.findall(r'\\todo\{', text))
print(f'{path}: {len(lines)} lines, {todos} \\todo, {len(labels)} labels, {len(bib)} bibitems')
if problems:
    print('PROBLEMS:'); [print(' ', p) for p in problems]; sys.exit(1)
print('syntax sanity check: OK (not a compilation)')
