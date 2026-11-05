import sys
sys.argv_saved = sys.argv
sys.argv = ['x']
exec(open('mord.py').read().split("for p in [int(a)")[0])
for p in [int(a) for a in sys.argv_saved[1:]]:
    mo = M_ord(p); bu = B2_U(p)
    k = (p - 1) // 2
    ok = (bu[0] == k * mo[0]) and sorted(bu[1]) == sorted(mo[1] * k)
    print("p=%d: B_2(F_p^2)_U = %s ; M_ord = %s ; B_U == M_ord^%d : %s" % (p, fmt(bu), fmt(mo), k, ok), flush=True)
