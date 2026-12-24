# Tillegg 2026-12-24: `Tammes`-pakking og ikke-sentrale `D_kappa`-snitt

Dette tillegget står ved siden av `v3.0` og `2026-12-23`-tillegget uten å røre noen av de frosne filene i hoved-mappen.

**Modulen samler `12` `Lean 4.37.1`-teoremer som forener eksakt `Tammes`-pakking med universelle ikke-sentrale `Borsuk`-grenser for alle `kappa >= 1`, og avdekker en konkret rettelse til `Labnotat 02`.**

```text
+------------------------------------------------------------------------+
|  PAKKING (Tammes)                                                      |
|    D_6 i Z[phi]          : 5*(n_i . n_j)^2 = ||n_i||^2 ||n_j||^2 (1/5) |
|    Ikosaeder +-D_6       : 12 hjørner på S^2 med eksakt 1/5-grense     |
|    Peres-24 i R^4        : 2*(u . v)^2 <= ||u||^2 ||v||^2  (1/2)       |
|    Peres-24 i (Z^9, G_9) : <z_i, z_j> in {-4,0,4}, norm 12 (1/9)       |
+------------------------------------------------------------------------+
|  IKKE-SENTRALE Y_{D_kappa, c}  (universelt over alle heltall kappa>=1) |
|    K_4-basis             : tvinger c = 0                               |
|    K_3-trippel           : tvinger |c| <= kappa / 3                    |
|    K_2-par               : tvinger |c| <= (kappa + 1) / 2  (+ vitne)   |
|    6 kube-flate-kjegler  : |c| > (kappa + 3) / 4  (gap (4c-k-3)/3(k-1))|
|    4 tetraeder-kjegler   : moteksempel ved k=325/19, c=100/19 > 191/38 |
|                            u=(5,-3,3,3), v=(3,5,0,0) i C_0, u . v = 0  |
|    4 tetraeder-kjegler   : lukket for |c| >= (3*kappa + 5) / 8 (1/72)  |
+------------------------------------------------------------------------+
```

## Rettelsen til `Labnotat 02`

I en kube-flate-kjegle i `R^3` er minste cosinus mellom to enhets-vektorer eksakt `-1 / 3`. Derfor gir terskelen `|c| > (kappa + 3) / 4` en universell `6`-deling med gap `(4 |c| - kappa - 3) / (3 (kappa - 1))`.

I en tetraeder-kjegle som `C_0 = {y + z >= 0, x + z >= 0, x + y >= 0}` er derimot minste cosinus `-1 / sqrt(3)` mellom et hjørne og midtpunktet på motstående kant. Derfor bryter `4`-delingen sammen over `(kappa + 3) / 4` ved `kappa = 325 / 19` og `c = 100 / 19`, og lukker først universelt fra `|c| >= (3 * kappa + 5) / 8` med fast heltalls-gap `1 / 72` via `676 > 675`.

## Filer

| Fil | Rolle |
| :--- | :--- |
| `TammesAndNoncentralDkappa.lean` | `12` teoremer i `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` |
| `verify_tammes_and_noncentral.py` | Eksakt `0`-flyttalls kontroll av pakking, moteksempel og `7 644` par på snitt |
| `SHA256SUMS.txt` | Sjekksummer for de tre filene over |

## Kontroll

```text
python3 -B verify_tammes_and_noncentral.py
lean TammesAndNoncentralDkappa.lean
sha256sum -c SHA256SUMS.txt
```
