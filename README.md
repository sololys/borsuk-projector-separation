# Borsuk-projektor-separasjon: `5D`, `8D` og `9D` uten flyttall

[`Orcid 0009-0006-0431-6637`](https://orcid.org/0009-0006-0431-6637) · [`DOI 10.5281/zenodo.25427606`](https://doi.org/10.5281/zenodo.25427606) · [`Lisens CC-BY-4.0`](LICENSE) · [`sololys`](https://github.com/sololys) · [`lila`](https://github.com/sololys/lila)

Dette rommet samler alle bevis-filene for projektor-stigen i `5D`, `8D` og `9D` flatt på ett sted.

**Arbeidet avgjør ikke det åpne `Borsuk`-vinduet fra dimensjon 4 til 8, men skiller fortegns-tap, likevekts-spenning og farge-tvang eksakt uten flyttall.**

```text
+-------------------------------------------------------------------------+
|  BORSUK PROJECTOR SEPARATION  ·  0.00 V DC  ·  0 FLOAT  ·  CC-BY-4.0    |
+------------------------------------+------------------------------------+
|  5D  DODECAHEDRON  (Z[phi])        |  9D  PERES 24 RAYS  (Z^9, G_9)     |
|  20 vertices  ·  12 face normals   |  24 rays  ·  108 edges  ·  24 K_4  |
|  6-part cover: d_F^2 <= 16/9 < 2   |  rank(R) = 99  ·  dim ker R^T = 9  |
|  D_6 simplex: 8/5 < 16/9 < 2       |  alpha(G) = 5  ·  chi(G) = 5 <= 10 |
|  Cross-mult: 72 < 80 < 90          |  G_9 = diag(1,1,1,2,2,2,2,2,2)     |
+------------------------------------+------------------------------------+
|  8D  QUADRIC SLICE  H=(1,1,-1,-1)  |  LEAN 4.37.1 KERNEL + ALL-M PROOF  |
|  16 rays  ·  56 edges  ·  12 K_4   |  6 decide  ·  1 universal oblique  |
|  rank(R_8D) = 52 · dim ker R^T = 4 |  5*D_8^2 >= 144 > 120 (chi <= 5)   |
|  chi(G_8D) = 4 <= 9  (break: 10)   |  0 sorryAx  ·  0 ofReduceBool      |
+------------------------------------+------------------------------------+
```

## Innhold i mappen

Alle kjørbare bevis, trykte artikler og kilde-filer ligger side om side i topp-nivået her.

| Fil | Språk og rolle |
| :--- | :--- |
| [`BorsukProjectorSeparation.lean`](BorsukProjectorSeparation.lean) | Frosset `Lean 4.37.1` bevis med 6 kjerne-sjekkede teoremer |
| [`BorsukObliqueProjectionBarrier.lean`](BorsukObliqueProjectionBarrier.lean) | Universelt `Lean 4.37.1` bevis for alle skrå `8D` hyperplan-projeksjoner av `Peres` |
| [`BorsukDualCapsAndWalshSlice.lean`](BorsukDualCapsAndWalshSlice.lean) | `Lean 4.37.1` bevis for 5 lineære halvromskapper, alle 9 `8D` koordinatsnitt og 9-delt kontinuerlig `Segre` og `Walsh`-dekke med `48/25 < 2` |
| [`BorsukLorentzAndCliffordClosure.lean`](BorsukLorentzAndCliffordClosure.lean) | Universelt `Lean 4.37.1` bevis for `Pi_4^B`, `Clifford` 9-sektor, `Pell` forskjøvet isotrop, `Lorentz (3,1,0)` og degenerert `(2,1,1)` |
| [`BorsukGrunbaumMemoryAndSkew.lean`](BorsukGrunbaumMemoryAndSkew.lean) | `Lean 4.37.1` bevis for `3D` `Grunbaum` i `Z[sqrt(3)]`, `9D` `Hodge`-minnetrapp og `8D` skjev `H_kappa`-barriere |
| [`BorsukPfaffSO3AndSkewClosure.lean`](BorsukPfaffSO3AndSkewClosure.lean) | Universelt `Lean 4.37.1` bevis for `Pfaff`-`SO(3)`-isomorfi, alle `(1,1,2)`-snitt og hele `H_kappa`-familien |
| [`BorsukKappa3ClosureAndAsymmetric220.lean`](BorsukKappa3ClosureAndAsymmetric220.lean) | Universelt `Lean 4.37.1` bevis for luknings-koordinat, `Gauß-planet` og `ROX-90`, rotfritt `kappa >= 3`-lemma, asymmetrisk `(2,2,0)`-lukking, harmonisert `kappa >= 29/10`-overlapp og generell `Clifford`-identitet |
| [`BorsukTwoSheetVeroneseGrids.lean`](BorsukTwoSheetVeroneseGrids.lean) | Universelt `Lean 4.37.1` bevis for to-lags `(1, 1, 2)` `Veronese`-gitter: blandet paritet `350 x 349` (`b = 2`) og `Ett hull i 9D` på `8 x 8` (`64` historier, `b = 3`) |
| [`BorsukV3NoncentralAndHex7.lean`](BorsukV3NoncentralAndHex7.lean) | Universelt `Lean 4.37.1` `v3.0`-bevis for `A_2` `7`-heksagon på `Y_{D_1}`, `(1, 3) mod 8` oktantklosser over hele `Y_{D_kappa}` (`kappa <= 7/5`), `(20, 21, 29)`-sektorer (`kappa >= 7/5`), asymmetrisk `(2,2,0)` med polsnitt `5*s^2 > 3*r^2`, og ikke-sentrale snitt `Y_{H,c}` (`3`-, `4`-, `5`- og `6`-delinger) |
| [`borsuk_projector_separation_verify.py`](borsuk_projector_separation_verify.py) | Ren `Python` sjekk for `5D`, `8D`, `9D` og fire skille-vitner uten flyttall |
| [`borsuk_projector_verify.py`](borsuk_projector_verify.py) | Uavhengig `Python` sjekk for `Peres` stigen `5`, `8` og `9` |
| [`verify_8d_projection_level_sets.py`](verify_8d_projection_level_sets.py) | Kontroll av alle 276 `Peres` par, nivå-mengde-lov og 26 689 skrå `8D` normaler uten flyttall |
| [`verify_peres_ladder.c`](verify_peres_ladder.c) | Kjørbar `ISO C11`-sjekk uten flyttall og uten deling |
| [`borsuk_z9_dual_coords_verify.c`](borsuk_z9_dual_coords_verify.c) | `ISO C11`-sjekk (`0 float`, `0 div`/`idiv`) for `Walsh`-tetraeder, 5 halvromskapper, dødsone-stråle, alle 9 `8D`-snitt og `Segre`-gitter |
| [`borsuk_8d_slice_closure_verify.c`](borsuk_8d_slice_closure_verify.c) | `ISO C11`-sjekk uten flyttall og deling for `Pi_4^B`, 209 628 `Clifford`-par, `Pell` og `Lorentz`-kjegler |
| [`borsuk_memory_skew_verify.c`](borsuk_memory_skew_verify.c) | `ISO C11`-sjekk uten flyttall og deling for `3D` `Cramer`-bevis, `9D` minnetrapp og `8D` `H_4`-vitne |
| [`borsuk_pfaff_so3_skew_closure_verify.c`](borsuk_pfaff_so3_skew_closure_verify.c) | `ISO C11`-sjekk uten flyttall og deling for `Pfaff`-`SO(3)`, `(1,1,2)`, `H_kappa` og `5D` `Z[phi]`-kontroll |
| [`borsuk_kappa3_closure_asymmetric_verify.c`](borsuk_kappa3_closure_asymmetric_verify.c) | `ISO C11`-sjekk uten flyttall, deling eller `__int128` for `S1` til `S6` inkludert `M = 225` på `[1, 2]` og `Pell`-stråler i `Z[i]` |
| [`borsuk_two_sheet_veronese_grids_verify.c`](borsuk_two_sheet_veronese_grids_verify.c) | `ISO C11`-sjekk uten flyttall, deling eller `__int128` for `Ett hull i 9D` (`64` historier, rang `7` mot `6`), syntetisk `350 x 349`-rundtur (`122 150` poster, `XOR = 0`) og paritets-splitt |
| [`borsuk_v3_noncentral_hex7_verify.py`](borsuk_v3_noncentral_hex7_verify.py) | Ren `Python`-paritetsverifikator (`XOR = 0`, `0 float`) for `A_2` `7`-heksagon, oktantklosser, asymmetrisk `(2,2,0)` og ikke-sentral `c`-trapp på `Y_{D_1,c}` |
| [`borsuk_v3_noncentral_hex7_verify.c`](borsuk_v3_noncentral_hex7_verify.c) | Divisjonsfri `ISO C11`-paritetsverifikator (`-mgeneral-regs-only`, `0` flyttall, `XOR = 0` mot Python `PARITY_XOR = a4b253863dfd4a97`) for `A_2` `7`-heksagon, faste og variable `Y_{D_kappa}`-klosser, asymmetrisk `(2,2,0)` og ikke-sentrale snitt |
| [`TORJUSEN_BORSUK_PROJECTOR_STRESS_SEPARATION.pdf`](TORJUSEN_BORSUK_PROJECTOR_STRESS_SEPARATION.pdf) | Engelsk sær-artikkel om skille mellom fortegnstap og spenning |
| [`TORJUSEN_BORSUK_PROJECTOR_STRESS_SEPARATION.tex`](TORJUSEN_BORSUK_PROJECTOR_STRESS_SEPARATION.tex) | `LaTeX`-kilde til den engelske sær-artikkelen |
| [`PERES_LADDER_5_8_9_EN.pdf`](PERES_LADDER_5_8_9_EN.pdf) | Engelsk utgave av `Peres`-stigen `5`, `8` og `9` på `Zenodo` |
| [`PERES_LADDER_5_8_9_EN.tex`](PERES_LADDER_5_8_9_EN.tex) | `LaTeX`-kilde til den engelske `Peres`-utgaven |
| [`PERES_LADDER_5_8_9_NO.pdf`](PERES_LADDER_5_8_9_NO.pdf) | Norsk utgave av `Peres`-stigen `5`, `8` og `9` på `Zenodo` |
| [`PERES_LADDER_5_8_9_NO.tex`](PERES_LADDER_5_8_9_NO.tex) | `LaTeX`-kilde til den norske `Peres`-utgaven |
| [`PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_NO.pdf`](PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_NO.pdf) | Datert norsk tillegg `v1.2` for `Gauß-planet`, `M = 225`, sekskantbeltet og samlet `8D`-sats |
| [`PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_NO.tex`](PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_NO.tex) | `XeLaTeX`-kilde til det daterte norske tillegget `v1.2` |
| [`PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_EN.pdf`](PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_EN.pdf) | Datert engelsk tillegg `v1.2` for `Gauß` plane, `M = 225`, hexagonal belt and unified `8D` theorem |
| [`PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_EN.tex`](PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_EN.tex) | `XeLaTeX`-kilde til det daterte engelske tillegget `v1.2` |
| [`addenda/2026-12-28_YD1_EXACT7_AND_CP2_9BALLS/`](addenda/2026-12-28_YD1_EXACT7_AND_CP2_9BALLS/) | Datert tillegg `v4.0`: `BorsukYD1Exact7.lean`, `BorsukCP2NineBalls.lean`, `0 float` `Python` og `C11`, samt tospråklige `PDF`-er |
| [`addenda/2026-12-28_SU3_ORBITS_AND_CP2_BALL_LOWER/`](addenda/2026-12-28_SU3_ORBITS_AND_CP2_BALL_LOWER/) | Datert tillegg `v4.1`: `SU3OrbitsAndCP2BallLower.lean` og tospråklige `PDF`-er for `SU(3)`-baner `<= 9` og kulegulv `>= 6` |
| [`addenda/2026-12-30_PERES24_L12_HALFTWIST/`](addenda/2026-12-30_PERES24_L12_HALFTWIST/) | Datert tillegg `L = 12`: `Peres24L12HalfTwist.lean` (`9` teoremer), `U_40` (`188` kanter, `dim ker = 13`, `chi = 5`) |
| [`addenda/2027-01-01_CP2_POLAR5_AND_CP3_MUB20/`](addenda/2027-01-01_CP2_POLAR5_AND_CP3_MUB20/) | Datert tillegg `v4.2.1`: `BorsukCP2PolarAndMUB20.lean` (`10` teoremer), lukkede dekker `b(CP^2) >= 5`, arvet `b(X_5), b(CP^3) >= 7`, volumvegg `m >= 7`, `20`-`MUB` `25/52`-vitne, `15D` stram ramme (`16`) og fem-base-motvektor (`11/25`) |
| [`lean-toolchain`](lean-toolchain) | Låst `Lean 4.37.1`-versjon for frakoblet `lake build` |
| [`lakefile.lean`](lakefile.lean) | Enkel pakke-definisjon uten eksterne avhengigheter |
| [`SHA256SUMS.txt`](SHA256SUMS.txt) | `SHA-256` kontrollsummer over alle 38 filene i mappen |

## Matematisk rekkevidde i `9D`, `8D` og `5D`

* **Fargeterskel i `9D` mot `8D`:** I `9D` tillater grensen til `Borsuk` 10 deler, slik at et brudd krever minst 11 farger mens `Peres` grafen bruker 5 farger. I `8D` tillater grensen 9 deler, slik at et brudd krever minst 10 farger mens snittene bruker 4 farger og enhver skrå hyperplan-projeksjon i hele `R^9` holder `5 * D_8^2 >= 144 > 120` med høyst 5 farger.
* **Reell mot kompleks projektor-stige:** Den reelle sporløse symmetriske stigen `Sym_0(R^d)` har dimensjon 2, 5, 9 og 14 og hopper over `8D`. Komplekse sporløse hermiteske `qutrit` projektorer i `H_0(C^3)` har reell dimensjon 8; i de daterte tilleggene `v4.0` og `v4.1` nedenfor er både `CP^2` og samtlige koadjungerte `SU(3)`-flaggbaner lukket til `<= 9`, mens generell `BORSUK_8D` står registrert som åpent spor i [`sololys/lila`](https://github.com/sololys/lila).
* **Endelig kjerne-sertifikat mot universell ulikhet:** Teoremet `dodecahedron_5d_exact_cover` kontrollerer det endelige `Z[phi]` polyedret i `Lean 4.37.1`, mens overgangen til den kontinuerlige enhets-sfæren `S^2` bevises analytisk i teorem 1 i sær-artikkelen. I [`BorsukObliqueProjectionBarrier.lean`](BorsukObliqueProjectionBarrier.lean) er den skrå `8D` sperren `144 > 120` og `256 > 216` bevist universelt for alle heltalls-normaler `m` i `Z^9` med `dotG9 m m > 0`, mens den frosne filen [`BorsukProjectorSeparation.lean`](BorsukProjectorSeparation.lean) står helt urørt.
* **Halvromskapper, alle 9 `8D`-snitt og kontinuerlig `Walsh`-kjegle:** [`BorsukDualCapsAndWalshSlice.lean`](BorsukDualCapsAndWalshSlice.lean) og [`borsuk_z9_dual_coords_verify.c`](borsuk_z9_dual_coords_verify.c) skiller alle 24 `Peres`-strålene bijektivt med 5 lineære halvrom i `(Z^9, G_9)` (kontinuerlig diameter `16/9`, `96/49` og skjerpet `187/98 < 2`, med dødsone-stråle `(2, 2, -2, -1)` på `[22, -74, -55, 66, 9]`), klassifiserer samtlige 9 koordinatsnitt `z_k = 0` i `8D` (3 `Walsh`-snitt med 16 stråler, 56 kanter, `ker = 4`, `chi = 4` og 6 kryss-snitt med 14 stråler, 39 kanter, `ker = 2`, `alpha = chi = 4`), og beviser at det kontinuerlige sentrale `8D` `Walsh`-snittet `h_1 = 0` dekkes av 9 lukkede `Segre`-sektorer uten ortogonale par (`48/25 < 2` over `Z`, og `15/8 < 2` med heksagonale `60`-graders buer).
* **Type B, `Clifford` 9-sektor og `Lorentz`-lukking i `8D`:** [`BorsukLorentzAndCliffordClosure.lean`](BorsukLorentzAndCliffordClosure.lean) og [`borsuk_8d_slice_closure_verify.c`](borsuk_8d_slice_closure_verify.c) beviser at de 40 kanoniske strålene i `Pi_4^B` deler seg i 24 `Peres`-stråler og 16 norm-3-stråler med felles skala `L = 12`. De antipode-invariante `Clifford`-kartene lukker sentrale isotrope snitt med 9 pytagoreiske sektorer og forskjøvne isotrope snitt over `|c| >= 3/17` med 4 kvadranter via `Pell`-gapet `50 > 49`. Kjegler med signatur `(3,1,0)` dekkes av 8 oktanter og degenererte `(2,1,1)`-kjegler dekkes av 1 polkalott pluss 8 oktanter.
* **Komplett stige fra `3D` til `9D`, minnetrapp og skjev `H_4`-barriere:** [`BorsukGrunbaumMemoryAndSkew.lean`](BorsukGrunbaumMemoryAndSkew.lean) og [`borsuk_memory_skew_verify.c`](borsuk_memory_skew_verify.c) forankrer `3D`-trinnet over `Z[sqrt(3)]` med `Grunbaum`-oktaederet `Omega_1` på 15 hjørner, naiv sperre `196 > 192` og fullstendig 4-biters lukking ved skala 60 med marginene `4 800 < 5 041` og `75 < 121`. I `9D` samler `W = 2` de 108 `Peres`-kantene i 90 ulike plan og 45 antipodale par med fargetall 2, full rang 9 og forfallsloven `79 * p^2 < q^2`. På skjeve `8D`-snitt krysser `Clifford`-vinkelen 120 grader eksakt ved `kappa = 3`, med konkret heltallsvitne på `H_4`.
* **`Pfaff`-`SO(3)`-isomorfi, `(1,1,2)`-lukking og hele `H_kappa`-familien:** [`BorsukPfaffSO3AndSkewClosure.lean`](BorsukPfaffSO3AndSkewClosure.lean) og [`borsuk_pfaff_so3_skew_closure_verify.c`](borsuk_pfaff_so3_skew_closure_verify.c) identifiserer `X_4` eksakt med `SO(3)` i `R^{3x3}` via ni symmetriske `{-1, 0, +1}`-matriser med Gram-matrise `4 * I_9`, der diameterkanter svarer til halve omdreininger på 180 grader. Alle rang-2 ubestemte `(1,1,2)`-snitt og sentralt kryss-snitt `Q_01 = 0` lukkes universelt med 8 rasjonale biter (`25 * ||y||^2 * ||y'||^2 <= 1 521 * (y . y')^2`), og hele `H_kappa`-familien for heltall `kappa >= 1` lukkes med høyst 9 biter (`8` biter for `kappa >= 2`, `Clifford` 9-sektor for `kappa = 1`).
* **Luknings-koordinat, `Gauss`-bro, rotfritt `kappa >= 3`-lemma og asymmetriske `(2,2,0)`-snitt:** [`BorsukKappa3ClosureAndAsymmetric220.lean`](BorsukKappa3ClosureAndAsymmetric220.lean) og [`borsuk_kappa3_closure_asymmetric_verify.c`](borsuk_kappa3_closure_asymmetric_verify.c) stenger ikke-målbart støv ute med `diam(cl(A)) = diam(A)` og viser konkret på `H_1` hvorfor 8 punktvise koner krever et uniformt heltallsgap (`v_m` presser vinkel-produktet mot null). Samtidig knyttes `zetaPlus` og `zetaMinus` eksakt til `z_a * z_b` og `z_a * conj(z_b)` i `Z[i]`, kordene `121/61` og `9/149` på `Michel 928` og den lineære `ROX-90`-regelen over `Peres`-24 bekreftes (`4` kollisjoner og `6` bytter som senker `d^2` fra `32` til `24`), og det rotfrie `kappa >= 3`-lemmaet (`3 * tu1^2 <= tu2^2`, belte `>= 1/189`, pol `> 1/63`) bevises universelt i ren `int64_t` og `Lean 4.37.1`. For generelle asymmetriske fire-parameters `(2,2,0)`-kjegler lukkes hele området `lambda_2 != mu_3` universelt i `9` biter, høy-skjevheten `lambda_1^2 > 2 * mu_4^2` lukkes universelt i `8` biter, og nær-isotrope snitt får rotfri `120`-graders tredeling i rent heltall. Det komplekse qutrit-sporet `CP^2` i `R^8` er lukket videre i tillegg `v4.0` og `v4.1` nedenfor.

* **Kompakthetsfri `v1.2`-lukking og samlet `8D`-sats:** [`PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_NO.pdf`](PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_NO.pdf) og [`PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_EN.pdf`](PERES_LADDER_5_8_9_ADDENDUM_2026_12_21_EN.pdf) står ved siden av de frosne `v1.0`-filene og samler hele `Gauß-planet` mot sekskantbeltet med eksplisitt heltallsgulv `M = 225` på `[1, 2]`, `45`-graders-splitt med `M = 1 331 200` for `kappa >= 2`, `M = 5 934 096` for `kappa >= 29/10`, `M = 35 721` for `kappa >= 3` og samlet sats `4 <= b(Y_H) <= 9` for alle sentrale snitt av `X_4`. Siste teorem `generalized_clifford_identity_and_rational_lt2_orth_free` og `S6`-porten i `C11` bekrefter den generelle `Clifford`-identiteten, `M = 225` på `185 296` monokromatiske par og `Pell`-strålene i `Z[i]`.

* **To-lags `Veronese`-gitter på `(1, 1, 2)`-snittet:** [`BorsukTwoSheetVeroneseGrids.lean`](BorsukTwoSheetVeroneseGrids.lean) og [`borsuk_two_sheet_veronese_grids_verify.c`](borsuk_two_sheet_veronese_grids_verify.c) skiller jevn og blandet rutenett-paritet uten eksterne bildefiler. Det jevne `8 x 8`-gitteret for `Ett hull i 9D` rommer `64` sekstakts-historier med `63 : 1` papir-kollaps i `z_6`, affin dimensjon `6` mot `5` for det hullede laget, `9` ortogonale diameter-kanter med `Peres`-trekant `{0, 7, 56}` i `B_o` og eksakt `Borsuk`-tall `b = 3` med monokromatisk gulv `u . v >= 14` (`28` på farge `1`, `14` på farge `2`). Blandet paritet `350 x 349` gir oddetalls-lås på alle tverr-par mellom lagene, bit-identisk `XOR = 0`-rundtur over `122 150` stokkede poster med divisjonsfritt binærsøk `seekaxis`, affin dimensjon `8` mot `5` per lag og eksakt `b = 2` med tverr-vitnet `-1` mot egenlags-gulvet `697`.
* **Paritetsprojeksjon, `7`-heksagon på `Y_{D_1}`, komplett `D_kappa`-lukking og ikke-sentrale snitt `Y_{H,c}` (`v3.0`):** [`BorsukV3NoncentralAndHex7.lean`](BorsukV3NoncentralAndHex7.lean) og [`borsuk_v3_noncentral_hex7_verify.c`](borsuk_v3_noncentral_hex7_verify.c) forankrer hele `8D`-konstruksjonen direkte i paritetsloven `P_{-u} = P_u` på kuleflaten og sporløs projeksjon `Q(u)` (`tr(H P_u) = c`). På sentralt isotropt snitt `Y_{D_1}` senker et eksakt Eisenstein `A_2`-heksagon øvre grense fra `9` til `b(Y_{D_1}) <= 7` (uniformt for `|c| <= 1`). Videre dekker `(1, 3) mod 8` oktantklosser hele området `1 <= kappa <= 7/5` og overlapper med `(20, 21, 29)`-sektorer ved `kappa >= 7/5` for `b(Y_{D_kappa}) <= 8` for alle `kappa >= 1`, mens `5*s_u^2 > 3*||u||^2` lukker alle asymmetriske `(2,2,0)`-snitt (`b(Y_{H,c}) <= 9`). For ikke-sentrale nivåsnitt `Y_{D_1,c}` tvinger `K_4` frem `c = 0`, `K_3` gir skarp terskel `|c| <= 1/3`, og eksakte heltallsgrenser gir `b(Y_{D_1,c}) = 3` (`|c| > 1/3`), `<= 4` (`|c| >= 3/17`), `<= 5` (`|c| >= 1/9`) og `<= 6` (`|c| >= 1/13`). Utvidet `v2.0` arkiv: `DOI 10.5281/zenodo.25492030`.
* **Speil-involusjon `R_u = 2 P_u - I`, eksakt `b(Y_{D_1}) = 7`, `CP^2` og `SU(3)`-baner (`v4.0` og `v4.1`, 2026-12-28):** Speilavbildningen `R_u = 2 P_u - I` for usentrert rang-1-projektor `P_u = u u^T / ||u||^2` bevarer diametralgrafen eksakt med skalering `2`, slik at ortogonale projektorer (`P_u P_v = 0`) svarer én-til-én til kommuterende speil (`R_u R_v = R_v R_u` for `u != +-v`). I `d = 3` har `R_u` egenverdier `(+1, -1, -1)` og `det(R_u) = +1` (selv en `180`-graders rotasjon i `SO(3)` med `R_u R_v = R_{u x v}` for `u perp v`), mens i `d = 4` har `R_u` determinant `-1` og hver diameterkant svarer til `180` grader i `SO(3)` via `Pfaff`-isomorfien `X_4 ~= SO(3)`. I datert tillegg `v4.0` ([`addenda/2026-12-28_YD1_EXACT7_AND_CP2_9BALLS/`](addenda/2026-12-28_YD1_EXACT7_AND_CP2_9BALLS/)) låser [`BorsukYD1Exact7.lean`](addenda/2026-12-28_YD1_EXACT7_AND_CP2_9BALLS/BorsukYD1Exact7.lean) eksakt `b(Y_{D_1}) = 7` (`6*m + 3 <= k*m` og 7-kvadrat-dekke), mens [`BorsukCP2NineBalls.lean`](addenda/2026-12-28_YD1_EXACT7_AND_CP2_9BALLS/BorsukCP2NineBalls.lean) lukker `b(CP^2) <= 9` i `H_0(C^3) = R^8` med ni skjeve gaussiske stråler i `Z[i]^3` (kvadrert diameter `<= 20 400 / 10 201 < 2`, `8 302` sertifiserte løvblad og `259` beskårne blader uten flyttall). I datert tillegg `v4.1` ([`addenda/2026-12-28_SU3_ORBITS_AND_CP2_BALL_LOWER/`](addenda/2026-12-28_SU3_ORBITS_AND_CP2_BALL_LOWER/)) lukker [`SU3OrbitsAndCP2BallLower.lean`](addenda/2026-12-28_SU3_ORBITS_AND_CP2_BALL_LOWER/SU3OrbitsAndCP2BallLower.lean) samtlige ikke-null koadjungerte `SU(3)`-flaggbaner `O_lambda` i `H_0(C^3)` til `<= 9` og beviser kulegulvet `N_ball(CP^2, t > 1/2) >= 6` via midtpunktlinjen `L_w = w^perp ~= S^2`.
* **Polar-linjegulv over lukkede dekker `b(CP^2) >= 5`, isometrisk arv `b(X_5), b(CP^3) >= 7`, volumvegg `m >= 7`, `20`-`MUB` `25/52`-vitne og `15D` stram ramme (`v4.2.1`, 2027-01-01):** I datert tillegg `v4.2.1` ([`addenda/2027-01-01_CP2_POLAR5_AND_CP3_MUB20/`](addenda/2027-01-01_CP2_POLAR5_AND_CP3_MUB20/)) beviser [`BorsukCP2PolarAndMUB20.lean`](addenda/2027-01-01_CP2_POLAR5_AND_CP3_MUB20/BorsukCP2PolarAndMUB20.lean) (`10` teoremer, `0 Mathlib`, `0 sorryAx`, `0 ofReduceBool`, `0` globale `axiom`, paritetssjekket med `0-float` Python og ISO `C11` `XOR == 0x0`): (1) ikke-vakuøs polar-linje-induksjon over lukkede dekker (`isClosed`, `cl`, `strictDiam`) på `L_x = x^perp ~= S^2` tvinger `5 <= b(CP^2) <= 9` for vilkårlige delmengder (via lukningsinvarians og klassisk Lusternik–Schnirelmann på `S^2`) samt `4 <= b(X_3) <= 6` på `S^1`; (2) kontinuerlig ortogonalitetsbevarende inklusjon `Y_{D_1} <= X_4 <= X_5` og `Y_{D_1} <= X_4 <= CP^3` løfter umiddelbart `b(X_4), b(X_5), b(CP^3) >= 7`; (3) universell induksjon beviser at Fubini–Study-volumgulvet for rene `t > 1/2`-kuler oppfyller `2^(m - 1) + 1 > m^2` for alle `m >= 7` (`65 > 49` på `CP^6` i `R^48`); (4) i eksakt `Z[i]^4`-aritmetikk med lengdevakter faller fire `MUB`-baser (`16` kuler) flatt til `1/4` på `B_4`, mens selv alle fem `MUB`-baser (`20` kuler) ryker på grensen `1/2` ved `(0, 0, 1, 1)` (`6` uavgjorte) og strengt under `1/2` ved død-sone-strålen `u_* = (2, -1, 2, 2)` (`||u_*||^2 = 13`, eksakt `25 / 52 < 1/2` på `7` stråler); og (5) løftet `Z(v) = s(v) v v^dagger - I_4` (`s(v) * ||v||^2 = 4`, `||Z(v)||_F^2 = 12`) oppfyller den fulle `15 x 15` 2-design ramme-identiteten `sum <Z(v_j), E_k>_F <Z(v_j), E_l>_F = 16 ||E_k||_F^2 delta_{kl}` i `H_0(C^4)`, mens en eksakt rasjonal fem-base-motvektor (`3` baser `(22, 22, 6, 0)/50` og `2` baser `(22, 22, 5, 1)/50`, maks `11/25 = 0,44`, `7 220 < 7 500`) avviser den fortegnsløse rammeskranken `1/4 + sqrt(3/80)` (ekte fem-base ramme-gulv ligger ved `(10 + sqrt(10)) / 30 ~ 0,4387`). Det som gjenstår i `8D` og videre oppover er eksakt `b(CP^2)` i `{5, 6, 7, 8, 9}`, eksakt `N_ball(CP^2, t > 1/2)` i `{6, 7, 8, 9}`, eksakt `b(X_3)` i `{4, 5, 6}`, globalt `9D`-dekke for `X_4`, samt generell `BORSUK_8D` for vilkårlige usymmetriske kropper i `4 <= d <= 8`.

## Kjør og etterprøv lokalt

Standardmålet i [`Makefile`](Makefile) hviler i `HOLD` ved `0,00 V` inntil du selv kaller en kontroll.

```bash
# Standardmål hviler trygt i HOLD (0.00 V DC, exit 1):
make

# Kjør Python, ISO C11 (-mgeneral-regs-only) og SHA-256-kontroll:
make verify

# Kjør full Lean 4.37.1 kjernekontroll av alle 43 teoremene:
make verify-lean
```

## Opphav i åpen historikk

Denne frittstående samlingen formaliserer og bygger videre på heltalls-konstruksjonen som først ble forankret offentlig i `Appendiks A` i `Bind XX` i [`sololys/skrivevaerelset`](https://github.com/sololys/skrivevaerelset/blob/8814006f8c5d24908bb4350f42a7908a1b9ca611/03_FERDIGE_BOKER_PDF/BIND_XX_PRAESENS_NON_GENERATUR_MONOGRAFI.pdf) ved `8814006` under `DOI 10.5281/zenodo.25421194` og i `C11`-verifikatoren i [`sololys/ky-rox-public-demonstrators`](https://github.com/sololys/ky-rox-public-demonstrators/blob/5805b4377f5d60430cc4b50a531c1ddea157cc55/L2_GATE/bind_xx_praesens_non_generatur.h) ved `5805b43`.

## Grense og ansvar

Dette er et avgrenset bevisrom på `L0` og `L1` under `INSPIRED_BY != IMPLEMENTS != PROVES` uten fysisk myndighet.

Se [`LICENSE`](LICENSE) og [`NOTICE`](NOTICE) for full rettighets-grense under `CC-BY-4.0`.

Forfatter er Marius Egerhei Torjusen i Risør, Norge.
