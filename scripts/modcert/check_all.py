"""TRUSTED side: re-check every certificate file in data/modcert/ from scratch.  usage: python3 -m scripts.modcert.check_all
Reads only the text files + bn.py (the statement) + fplin/modules/norton/steinberg (checker code)."""
import glob
import os
import sys
import time

from . import cert_a, cert_b, cert_st

D = os.path.join(os.path.dirname(__file__), "..", "..", "data", "modcert")


def main():
    bad = 0
    for path in sorted(glob.glob(os.path.join(D, "cert*.txt"))):
        name = os.path.basename(path)
        txt = open(path).read()
        chk = {"certA": cert_a.check, "certB": cert_b.check, "certSt": cert_st.check}[name.split("_")[0]]
        t = time.time()
        try:
            facts = chk(txt)
            print(f"OK    {name:36s} {time.time() - t:6.1f}s  {facts}")
        except Exception as e:                                    # noqa: BLE001
            bad += 1
            print(f"FAIL  {name}: {type(e).__name__}: {e}")
    print("all certificates verified" if not bad else f"{bad} FAILED")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
