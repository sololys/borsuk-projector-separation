/-
  addenda/2026-12-24_PUBLIC_API/PublicApiTammes.lean
  Standalone Lean 4.37.1 interface lock for Pillar 3 (4 core headline theorems
  in TammesAndNoncentralDkappa.lean). Kept separate from PublicApi.lean because
  the sealed TammesAndNoncentralDkappa.lean defines `ZPhi` in the root namespace.
-/

import TammesAndNoncentralDkappa

namespace BorsukProjectorSeparation.PublicApiTammes

-- Pillar 3: Noncentral cones (6-cube vs 4-tetra) and Tammes packing (4)
#check @noncentral_dkappa_six_cube_cones_cover_gap
#check @tetrahedron_4cone_counterexample_above_k3_over_4
#check @noncentral_dkappa_four_tetra_cones_cover_gap
#check @peres24_g9_packing_one_ninth

-- Axiom audit (4 core theorems; must yield 0 sorryAx and 0 ofReduceBool)
#print axioms noncentral_dkappa_six_cube_cones_cover_gap
#print axioms tetrahedron_4cone_counterexample_above_k3_over_4
#print axioms noncentral_dkappa_four_tetra_cones_cover_gap
#print axioms peres24_g9_packing_one_ninth

end BorsukProjectorSeparation.PublicApiTammes
