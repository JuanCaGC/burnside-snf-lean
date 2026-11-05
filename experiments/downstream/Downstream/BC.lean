import SNFCert.Lib.BCCert

/-! Downstream use 2: the BC library (`SNFCert.Lib.BCGeneric`/`GroupTab` through `#bc_cert`) on the cyclic group C₃.
Files `data/C3.group`, `data/C3.cert` are COPIES of the repo's `tests/golden/` ones. -/

#bc_cert group "Downstream/data/C3.group" n 2 cert "Downstream/data/C3.cert" as C3_cert

#check @C3_cert
#print axioms C3_cert
