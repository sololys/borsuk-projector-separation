# Tillegg 2026-12-24: Bilineær diameter-bryter, fase-tabell `d = 5..9` og `t = +-1/3`-nullpunkt i `9D`

Dette tillegget står ved siden av de tidligere forseglede tilleggene under `addenda/` uten å røre noen eksisterende filer.

**Modulen formaliserer i fritt-stående `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` hele overgangen mellom ortogonalt Borsuk-regime (`90` grader) og antipodalt Tammes-regime (`180` grader) under den bilineære kjernen `2 * D^2_{a,b}(s) = (2 - s) * (2*a + (2 + s)*b)` på rotskallet `D_d` (`r^2 = 2`), samt den eksakte fase-tabellen for `d in {5, 6, 7, 8, 9}`, skala-fellen `1 : 162` på `D_9`, det kubiske bunnpunktet i `d = 7` og det rasjonale nullpunktet `t = +-1/3` i `d = 9`.**

```text
+--------------------------------------------------------------------------+
|  PARITY SWITCH  ·  D_d (r^2 = 2)  ·  5 <= d <= 9  ·  0 FLOAT             |
|    (a : b) = (1 : 3)  ->  90 deg eier veggen       (val = 16)            |
|    (a : b) = (1 : 2)  ->  90 deg = 120 deg balanse (val = 12)            |
|    (a : b) = (1 : 1)  -> 120 deg eier veggen       (val =  9 > 8)        |
|    (a : b) = (3 : 2)  -> 120 deg = 180 deg balanse (val = 24)            |
|    (a : b) = (2 : 1)  -> 180 deg eier veggen       (val = 16)            |
|    d = 9 nullpunkt    -> <Q_hat(e_1), Q_hat(+-1_9)>_F = 0 (t = +-1/3)    |
|    Skala-felle D_9    -> d^2 * B^2 * r^2 = 162  (1 : 162)                |
+--------------------------------------------------------------------------+
```

## Filer

| Fil | Rolle |
| :--- | :--- |
| `ParitySwitchD5D9.lean` | `9` kjerne-sjekkede teoremer i `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` |
| `verify_parity_switch_d5_d9.py` | Fritt-stående `0`-flyttalls og `0`-divisjons kontroll av brytere, fase-tabell og `9D`-nullpunkt |
| `SHA256SUMS.txt` | `SHA-256` kontroll-summer for de tre filene over |

## Kontroll

```text
python3 -B verify_parity_switch_d5_d9.py
lean ParitySwitchD5D9.lean
sha256sum -c SHA256SUMS.txt
```
