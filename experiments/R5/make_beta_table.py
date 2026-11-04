import re, glob, math
rows = {}
for f in sorted(glob.glob('beta_*.out')):
    for line in open(f):
        m = re.match(r"H=(\S+) \|H\|=(\d+) beta=(\d+) beta_Q=(\d+)\s+\[(.*)\]", line)
        if not m: continue
        name, order, beta, betaq, body = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), m.group(5)
        ns = {int(a): b.strip() for a, b in re.findall(r"n=(\d+):([^;]*)", body)}
        rows[name] = (order, beta, betaq, ns)
def key(item): return (item[1][0], item[0])
out = ["| H | \\|H\\| | n computed | β(H) | β_Q(H) | literal: 2^β ≤ \\|H\\| | rational: 3^(β_Q−1) ≤ \\|H\\| | highest nonzero B_n(H) |", "|---|---|---|---|---|---|---|---|"]
for name, (order, beta, betaq, ns) in sorted(rows.items(), key=key):
    top = ns.get(beta, '?')
    lit = "yes" if 2 ** beta <= order else "**NO**"
    rat = "yes" if 3 ** (betaq - 1) <= order else "**NO**"
    nmax = max(ns)
    lb = "≥" if beta == nmax else ""
    lbq = "≥" if betaq == nmax else ""
    out.append("| %s | %d | 1..%d | %s%d | %s%d | %s | %s | B_%d = %s |" % (name.replace('x', '×'), order, nmax, lb, beta, lbq, betaq, lit, rat, beta, top))
open('beta_table.md', 'w').write("\n".join(out) + "\n")
print("\n".join(out)); print(len(rows), "groups")
