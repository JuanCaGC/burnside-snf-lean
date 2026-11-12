import SNFCert.BC.BC2A5

/-!
# Demo 5 — A₅

Run from the project root:  `lake env lean demo/Demo5_A5.lean`

`BC2_A5 : Nonempty (BCModel 2 a5E ≃+ (Fin 3 → ZMod 2))` for `alternatingGroup (Fin 5)`.  The heavy part (2939×209 matrix, staged data,
kernel checks, ≈ 800 CPU-s) is NOT recomputed here: we import the already-built module `SNFCert.BC.BC2A5` and only print
the statement and its axioms.  (`lake build SNFCert.BC.BC2A5` is the way to rebuild it.)
-/

open SNFCert SNFCert.BC

#check @BC2_A5
#print axioms BC2_A5
