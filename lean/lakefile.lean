import Lake
open Lake DSL

package fourStateResearch

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.8.0"

@[default_target]
lean_lib FourState where
  roots := #[`FourState, `FiniteChecks, `AuditAlgebra, `GeneralSigns, `MixedSymmetry,
             `RayCertificate, `GlobalReduction, `CriticalExample, `ClosedImage,
             `PluckerWalsh, `WalshUnitary, `RadialSections, `BlockGap, `PhaseCount]
