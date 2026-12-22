import Lake
open Lake DSL

package «borsuk-projector-separation» where
  -- Standalone zero-Mathlib kernel-checked package (Lean 4.37.1).

@[default_target]
lean_lib «BorsukProjectorSeparation» where
  roots := #[`BorsukProjectorSeparation, `BorsukObliqueProjectionBarrier, `BorsukDualCapsAndWalshSlice, `BorsukLorentzAndCliffordClosure, `BorsukGrunbaumMemoryAndSkew, `BorsukPfaffSO3AndSkewClosure, `BorsukKappa3ClosureAndAsymmetric220, `BorsukTwoSheetVeroneseGrids, `BorsukV3NoncentralAndHex7]
