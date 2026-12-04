import NoCompiler.Deployment.Certificate
import RelTests.DeploymentFixtures

namespace NoCompiler.Deployment.Fixtures

private def emptySig : Typed.Sig := ⟨[],[],[],[],.tt,[],[],[],.tt,0,false⟩

example : Rel.sigPreOk emptySig [.br .beq (.var 2) (.lit (lowerStack rvLeft).sp)] = false :=
  by decide +kernel

example : A64.Rel.sigPreOk2 emptySig emptySig [.br .beq (.var 31) (.lit (lowerStack rvLeft).sp)] = false :=
  by decide +kernel

example : Rel.DagSig.sigInputOk emptySig (2,0,2) = false :=
  by decide +kernel

end NoCompiler.Deployment.Fixtures
