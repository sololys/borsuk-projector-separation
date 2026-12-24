/-
  addenda/2026-12-24_PUBLIC_API/PublicApiKolmogorov.lean
  Standalone Lean 4.37.1 interface lock for Pillar 4a (1 core headline theorem
  in KolmogorovPeres24.lean). Kept separate from PublicApi.lean because the
  sealed KolmogorovPeres24.lean defines `dot4` in the root namespace.
-/

import KolmogorovPeres24

namespace BorsukProjectorSeparation.PublicApiKolmogorov

-- Pillar 4 (Kolmogorov 8-width lower bound): exact 4/3 (1/12 normalized) (1)
#check @kolmogorov_lower_bound

-- Axiom audit (1 core theorem; must yield 0 sorryAx and 0 ofReduceBool)
#print axioms kolmogorov_lower_bound

end BorsukProjectorSeparation.PublicApiKolmogorov
