/-
  addenda/2026-12-24_PUBLIC_API/PublicApi.lean
  Unified Lean 4.37.1 public interface lock over all 10 namespace-compatible
  modules (5 frozen Zenodo v3.0 root modules + 5 namespaced addenda: 12 core
  headline theorems).
  The two earlier standalone root-namespaced addenda (TammesAndNoncentralDkappa
  defining root `ZPhi`, and KolmogorovPeres24 defining root `dot4`) are locked
  side-by-side in PublicApiTammes.lean (4 theorems) and PublicApiKolmogorov.lean
  (1 theorem) so zero frozen bytes are modified anywhere in the repository.
-/

-- Frozen root modules (Zenodo 10.5281/zenodo.25592427)
import BorsukProjectorSeparation
import BorsukObliqueProjectionBarrier
import BorsukDualCapsAndWalshSlice
import BorsukGrunbaumMemoryAndSkew
import BorsukPfaffSO3AndSkewClosure

-- Namespaced addenda (resolved via LEAN_PATH without modifying lakefile.lean)
import KalaiHannerAnd24Cell
import Peres24LinearMinHamming6
import Peres24F4EdgeSplit
import ParitySwitchD5D9
import QuadricsH2R45Peres24

open KalaiHanner
open Peres24MinHamming
open Peres24F4EdgeSplit
open ParitySwitchD5D9
open QuadricsH2R45

namespace BorsukProjectorSeparation.PublicApi

-- Pillar 1: Peres-24 and the universal 8D projection barrier (3)
#check @peres_9d_five_coloring_and_alpha_five
#check @peres_8d_universal_oblique_projection_barrier
#check @walsh_8d_segre_nine_sector_universal_barrier

-- Pillar 2: Anisotropy, skew breakdown, and signature closure (2)
#check @anisotropic_skew_clifford_barrier_broken
#check @anisotropic_h_kappa_all_integers_nine_part_closure

-- Pillar 4 (coding lower bound): linear-projection Hamming distance (1)
#check @peres24_linear_min_hamming_ge_6

-- Pillar 5: F_4 duality, 24-cell, and D_5..D_9 parity switch (3)
#check @peres24_f4_edge_split_18_18_72
#check @cell24_self_dual_and_above_hanner
#check @d5_to_d9_phase_table

-- Pillar 6: Exact L0 operators over Peres-24 under G_9 (3)
#check @h2_preserves_g9_h1_order2
#check @r45_preserves_g9_h1_order4
#check @half_twist_8_8_8_split

-- Axiom audit (12 core theorems; must yield 0 sorryAx and 0 ofReduceBool)
#print axioms peres_9d_five_coloring_and_alpha_five
#print axioms peres_8d_universal_oblique_projection_barrier
#print axioms walsh_8d_segre_nine_sector_universal_barrier
#print axioms anisotropic_skew_clifford_barrier_broken
#print axioms anisotropic_h_kappa_all_integers_nine_part_closure
#print axioms peres24_linear_min_hamming_ge_6
#print axioms peres24_f4_edge_split_18_18_72
#print axioms cell24_self_dual_and_above_hanner
#print axioms d5_to_d9_phase_table
#print axioms h2_preserves_g9_h1_order2
#print axioms r45_preserves_g9_h1_order4
#print axioms half_twist_8_8_8_split

end BorsukProjectorSeparation.PublicApi
