import SNFCert.NegativeTests
import SNFCert.NegativeTestsC10
import SNFCert.Cert.TestSmall
import SNFCert.Cert.TestS5
import SNFCert.Cert.TestS6
import SNFCert.Cert.TestNegative
import SNFCert.Cert.TestTarget
import SNFCert.Cert.TestEdge
import SNFCert.Cert.TestDataDep
import SNFCert.Lib.GroupTabTests
import SNFCert.Lib.TestBCCmd
import SNFCert.Lib.TestDataDep

/-!
# Test aggregate (not part of the library)

Negative tests and command tests.  They are deliberately NOT imported by the root `SNFCert.lean`: some of them
contain fixtures that must be rejected (for example `SNFCert.Cert.TestTarget.RmSorry`, a term that depends on
`sorryAx`, used to test that `#snf_cert … target` refuses such a target).  Keeping them here means that no
declaration reachable from `SNFCert.lean` depends on a forbidden axiom.

`lake build` still builds this file (it is a default target), so the tests run on every build and in CI.
-/
