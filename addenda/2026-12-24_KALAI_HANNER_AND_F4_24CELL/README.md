# Tillegg 2026-12-24: Hanner-polytoper, `3^d`-rekursjon og `F_4`-dualitet for `Peres-24`

Dette tillegget står ved siden av `v3.0`, `2026-12-23`-tillegget og `2026-12-24`-tillegget (`doi:10.5281/zenodo.25588147`) uten å røre noen av de frosne filene i hoved-mappen.

**Modulen samler `9` fritt-stående `Lean 4.37.1`-teoremer (sju uten aksiomer, null `sorry`, null `native_decide`) som forankrer Hanner-rekursjonen `s(H) = 3^d`, polar dualitet for `3`-kuben og oktaederet, samt den eksakte `F_4`-spaltingen av `Peres-24` i to duale `24`-celler.**

```text
+--------------------------------------------------------------------------+
|  HANNER-REKURSJON OG POLAR DUALITET                                      |
|    HannerTree           : seg | prod a b | freeSum a b                   |
|    Involusjon           : t.dual.dual = t, dim_dual, faces_dual (0 ax.)  |
|    Hoved-teorem         : t.faces = 3 ^ t.dim  (eksakt for alle d >= 1)  |
|    3-kube <-> oktaeder  : [8, 12, 6] <-> [6, 12, 8], s = 27 = 3^3        |
+--------------------------------------------------------------------------+
|  24-CELLEN OG F_4-SPALTINGEN AV PERES-24                                 |
|    Selv-dual 24-celle   : [24, 96, 96, 24], s = 241 > 81 = 3^4           |
|    Celle A (A u Be u Bo): 24 hjørner, norm^2 = 4, 8 naboer -> 96 kanter  |
|    Dual (C1 u C2 u C3)  : 24 hjørner, norm^2 = 2, 8 naboer -> 96 kanter  |
|    Oktaeder-fasetter    : hver dual-rot makser dot <= 2 på 6 hjørner     |
|    Peres-24-bijeksjon   : 12 + 12 antipode-par = 48 F_4-røtter (24/24)   |
+--------------------------------------------------------------------------+
```

## Avgrensning og litteratur-merknad

Kalais `3^d`-formodning for generelle sentral-symmetriske polytoper i dimensjon `d >= 5` er fortsatt et åpent problem og står uavgjort (`HOLD`). Teoremene her formaliserer kun Hanner-rekursjonen, konkrete `f`-vektorer og den eksakte `F_4`-dualiteten til `Peres-24`.

Resultatet for sentrale hyperplan-snitt av Hanner-polytoper (Peiwei Wu og Qian Peng, november 2026) omtales kun som ikke-fagfellevurdert preprint (`hexagonmath.org` og ResearchGate) og brukes ikke som forutsetning i noen av bevisene her.

## Filer

| Fil | Rolle |
| :--- | :--- |
| `KalaiHannerAnd24Cell.lean` | `9` teoremer i `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` |
| `verify_kalai_hanner_24cell.py` | Eksakt `0`-flyttalls kontroll av Hanner-trær, `24`-celler, `24` oktaeder-fasetter og `Peres-24`-bijeksjon |
| `SHA256SUMS.txt` | Sjekk-summer for de tre filene over |

## Kontroll

```text
python3 -B verify_kalai_hanner_24cell.py
lean KalaiHannerAnd24Cell.lean
sha256sum -c SHA256SUMS.txt
```
