# Tillegg 2026-12-24: Offentlig teorem-indeks og kompilert `PublicApi`-lås (`17` bærende kjerne-teoremer)

Dette tillegget samler den strukturerte oversikten over samtlige `16` `Lean 4.37.1`-filer i `borsuk-projector-separation` (`100` registrerte teoremer, `116` offentlige `theorem`-deklarasjoner og `255` private hjelpere = `371` totalt) uten å endre én eneste byte i de `SHA-256`-frosne rot-filene (`Zenodo 10.5281/zenodo.25592427`), tidligere forseglede tillegg eller `lakefile.lean`.

```text
+----------------------------------------------------------------------------+
|  BORSUK PROJECTOR SEPARATION  ·  PUBLIC API LOCK  ·  LEAN 4.37.1           |
|    Kjerne-indeks   : 17 bærende hovedteoremer fordelt på 6 søyler          |
|    Støtte-teoremer : 44 følgesetninger, signaturer og skarphets-vitner     |
|    Hjelpe-lag      : 55 fargeskruer og lokale oppladnings-lemmaer (urørt)  |
|    Navnerom-lås    : 12 samlet + 4 Tammes (ZPhi) + 1 Kolmogorov (dot4)     |
|    Frosne filer    : 0 byte endret i roten, tidligere tillegg og lakefile  |
|    Aksiom-sjekk    : 17/17 med 0 sorryAx og 0 ofReduceBool                 |
+----------------------------------------------------------------------------+
```

## De `17` bærende hovedteoremene (seks søyler)

### Søyle 1: `Peres-24` og det universelle `8D`-projeksjonsstengselet (`3`)

| Teorem | Fil | Hva som låses |
| :--- | :--- | :--- |
| `peres_9d_five_coloring_and_alpha_five` | `BorsukProjectorSeparation.lean` | Kromatisk tall og uavhengighets-tall lik `5` for `Peres-24` i `9D`. |
| `peres_8d_universal_oblique_projection_barrier` | `BorsukObliqueProjectionBarrier.lean` | Universelt stengsel for alle skrå hyperplan-projeksjoner i `8D`. |
| `walsh_8d_segre_nine_sector_universal_barrier` | `BorsukDualCapsAndWalshSlice.lean` | Universelt `9`-sektorstengsel over det sentrale `8D` `Walsh`-snittet. |

### Søyle 2: Anisotropi, skjevhet og signatur-lukking (`2`)

| Teorem | Fil | Hva som låses |
| :--- | :--- | :--- |
| `anisotropic_skew_clifford_barrier_broken` | `BorsukGrunbaumMemoryAndSkew.lean` | Viser eksakt hvor det isotrope `Clifford`-stengselet ryker ved `kappa = 3`. |
| `anisotropic_h_kappa_all_integers_nine_part_closure` | `BorsukPfaffSO3AndSkewClosure.lean` | Lukker hele den heltallige `H_kappa`-familien i høyst `9` deler. |

### Søyle 3: Ikke-sentrale kjegler (`6`-kube mot `4`-tetraeder) og `Tammes`-pakking (`4`)

| Teorem | Fil | Hva som låses |
| :--- | :--- | :--- |
| `noncentral_dkappa_six_cube_cones_cover_gap` | `addenda/2026-12-24_TAMMES_AND_NONCENTRAL_DKAPPA/TammesAndNoncentralDkappa.lean` | Skarp `6`-kubekjegle-dekning med gulv `-1/3` helt ned til `|c| > (kappa + 3) / 4`. |
| `tetrahedron_4cone_counterexample_above_k3_over_4` | `addenda/2026-12-24_TAMMES_AND_NONCENTRAL_DKAPPA/TammesAndNoncentralDkappa.lean` | Motbeviser `4` tetraeder-kjegler rett over `(kappa + 3) / 4` (svakere gulv `-1 / sqrt(3)`). |
| `noncentral_dkappa_four_tetra_cones_cover_gap` | `addenda/2026-12-24_TAMMES_AND_NONCENTRAL_DKAPPA/TammesAndNoncentralDkappa.lean` | Skarp `4`-tetraeder-dekning over den høyere `|c|`-terskelen der gulvet `-1 / sqrt(3)` lukker. |
| `peres24_g9_packing_one_ninth` | `addenda/2026-12-24_TAMMES_AND_NONCENTRAL_DKAPPA/TammesAndNoncentralDkappa.lean` | Pakkegrense `1 / 9` for `Peres-24` under diagonal-metrikken `G_9`. |

### Søyle 4: Kodeteori og `Kolmogorov` `8`-bredde (`2`)

| Teorem | Fil | Hva som låses |
| :--- | :--- | :--- |
| `kolmogorov_lower_bound` | `addenda/2026-12-23_KOLMOGOROV_PERES24/KolmogorovPeres24.lean` | Eksakt nedre affin `8`-bredde `4 / 3` (`1 / 12` normalisert) over `Peres-24`. |
| `peres24_linear_min_hamming_ge_6` | `addenda/2026-12-24_PERES24_LINEAR_MIN_HAMMING_6/Peres24LinearMinHamming6.lean` | Universell nedre grense `min d_H(c_lin, c_valid) >= 6` over alle lovlige `5`-farginger. |

### Søyle 5: `F_4`-dualisme, `24`-cellen og paritets-skiftet `D_5..D_9` (`3`)

| Teorem | Fil | Hva som låses |
| :--- | :--- | :--- |
| `peres24_f4_edge_split_18_18_72` | `addenda/2026-12-24_PERES24_F4_EDGE_SPLIT_18_18_72/Peres24F4EdgeSplit.lean` | Eksakt kant-spalting `18 + 18 + 72 = 108` mellom primær og dual `24`-celle. |
| `cell24_self_dual_and_above_hanner` | `addenda/2026-12-24_KALAI_HANNER_AND_F4_24CELL/KalaiHannerAnd24Cell.lean` | Selv-dual `24`-celle med `s = 241 > 81 = 3^4` over Hanner-gulvet. |
| `d5_to_d9_phase_table` | `addenda/2026-12-24_PARITY_SWITCH_D5_D9/ParitySwitchD5D9.lean` | Samlet heltalls-fasetabell fra `5D` til `9D`. |

### Søyle 6: Eksakte `L0`-operatorer over `Peres-24` under `G_9` (`3`)

| Teorem | Fil | Hva som låses |
| :--- | :--- | :--- |
| `h2_preserves_g9_h1_order2` | `addenda/2026-12-24_QUADRICS_H2_R45_PERES24/QuadricsH2R45Peres24.lean` | `H_2 (+) H_2` bevarer `G_9`, låser `h_1`, bytter `24`-celler og har orden `2` i `9D`. |
| `r45_preserves_g9_h1_order4` | `addenda/2026-12-24_QUADRICS_H2_R45_PERES24/QuadricsH2R45Peres24.lean` | Faraday `R_45 (+) R_45` bevarer `G_9`, låser `h_1` og har orden `4` i `9D` via `Q(-u) = Q(u)`. |
| `half_twist_8_8_8_split` | `addenda/2026-12-24_QUADRICS_H2_R45_PERES24/QuadricsH2R45Peres24.lean` | Halv-vridningen `I_2 (+) H_2` spalter `Peres-24` i `8` bevarte (`A u C_1`), `8` på `||v||^2 = 3` (`Pi_4^B`) og `8` på `||v||^2 = 6`. |

## Navnerom-funn under kompilering

Under sammensying av alle `12` direkte modulene fanget `Lean 4.37.1` to ekte rot-navneromskollisjoner i tidligere forseglede, fritt-stående tillegg:

- `TammesAndNoncentralDkappa.lean` definerer `ZPhi` i rot-navnerommet (kolliderer med `BorsukProjectorSeparation.ZPhi`).
- `KolmogorovPeres24.lean` definerer `dot4` i rot-navnerommet (kolliderer med `BorsukProjectorSeparation.dot4`).

Fordi begge tilleggene allerede er `SHA-256`-forseglet, rører vi ingen av dem. I stedet låser vi alle `10` navneroms-kompatible modulene samlet i `PublicApi.lean` (`12` teoremer) og legger `PublicApiTammes.lean` (`4` teoremer) og `PublicApiKolmogorov.lean` (`1` teorem) side om side.

## Filer og kontroll

- `PublicApi.lean`: Samlet `Lean 4.37.1`-lås over alle `10` kompatible moduler (`5` frosne rot-moduler og `5` navnerom-tillegg, `12` hovedteoremer).
- `PublicApiTammes.lean`: Fritt-stående `Lean 4.37.1`-lås for `TammesAndNoncentralDkappa` (`4` hovedteoremer).
- `PublicApiKolmogorov.lean`: Fritt-stående `Lean 4.37.1`-lås for `KolmogorovPeres24` (`1` hovedteorem).
- `verify_public_api.sh`: Frakoblet `Lean 4.37.1`-kontroll via midlertidig `/tmp` `LEAN_PATH` uten én eneste byte endret i roten.
- `SHA256SUMS.txt`: `SHA-256` kontroll-summer for tillegget.

```text
sh addenda/2026-12-24_PUBLIC_API/verify_public_api.sh
make verify
```
