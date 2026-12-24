# Tillegg 2026-12-24: Eksakt globalt minimum `min d_H = 6` for lineær `Peres-24`-regel og `ROX-90`-torus

Dette tillegget står ved siden av `v3.0`, `2026-12-23`-tillegget og `2026-12-24`-tilleggene uten å røre noen av de frosne filene i hoved-mappen.

**Modulen beviser universelt i fritt-stående `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` at den beste lineære regelen `a = (2, 1, 0, 1, 2, -2, -1, 2, -1) mod 5` over `Peres-24` har eksakt globalt Hamming-minimum `min d_H(c_lin, c_gyldig) = 6` over alle gyldige fem-farginger.**

```text
+--------------------------------------------------------------------------+
|  PERES-24  ·  ALFA <= 5  ·  GLOBALT MINIMUM d_H = 6                      |
|    64-trippel-sperre   : hvert (A, Be, Bo)-valg tømmer minst én C-rad    |
|    Uavhengighetstall   : alpha(Peres-24) <= 5 (universelt for alle P)    |
|    Lineær regel c_lin  : 6 punkter i spor 1..4, 0 i spor 5, 4 konflikter |
|    Dueslag + klikktak  : |c^-1(0)| >= 4, høyst 2 i Bo u C2 -> >= 2 ute   |
|    Konflikt-matching   : 4 disjunkte kanter i Bo u C2 (d^2 = 32) -> >= 4 |
|    Eksakt globalt gulv : 4 + 2 = 6, nådd av cValid (d_H = 6, maks 24)    |
|    ROX-90 60-gitter    : x = (2u - r) mod 60, r = (2u - x) mod 60, 24/24 |
+--------------------------------------------------------------------------+
```

## Avgrensning

Resultatet gjelder den konkrete `24`-punkts-mengden `Peres-24` i `(Z^9, G_9)` og uttaler seg ikke om generelle mengder i `R^8` eller `R^9`. Torus-kartet `ROX-90` er en koordinat-visning av de seks tetradene og fem sporene, mens alle avstander (`16`, `24`, `32`) måles i `9D`.

## Filer

| Fil | Rolle |
| :--- | :--- |
| `Peres24LinearMinHamming6.lean` | `8` kjerne-sjekkede teoremer i `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` |
| `verify_peres24_linear_min_hamming_6.py` | Fritt-stående `0`-flyttalls kontroll av `64`-trippel-sperren, globalt minimum `6` og `ROX-90` med `XOR == 0` |
| `SHA256SUMS.txt` | `SHA-256` kontroll-summer for de tre filene over |

## Kontroll

```text
python3 -B verify_peres24_linear_min_hamming_6.py
lean Peres24LinearMinHamming6.lean
sha256sum -c SHA256SUMS.txt
```
