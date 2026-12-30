# Tillegg 2026-12-30: Felles `L = 12`-løft av `Peres-24` og halvvridningen `I_2 (+) H_2`

Dette tillegget står side om side med tidligere forseglede tillegg under `addenda/` uten å røre noen frosne rotfiler.

**Modulen formaliserer i fritt-stående `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` det divisjonsfrie `L = 12`-løftet som samler alle `40` strålene fra `Peres-24` og halvvridningen `I_2 (+) H_2` på én felles 9D-sfære under `G_9`, samt eksakt kantspalting `18 + 18 + 72 = 108` og kantoverlevelse `68` av `108`.**

```text
+--------------------------------------------------------------------------+
|  PERES-24  ·  L = 12  ·  I_2 (+) H_2  ·  SFÆRENORM 108  ·  0 FLOAT       |
|    Primær/dual kantspalting    : 18 (P-P) + 18 (D-D) + 72 (P-D) = 108    |
|    Felles 9D-sfære (40 stråler): <z, z>_{G_9} = 108 (24 + 8 + 8)         |
|    Tvilling-symmetri (H_2+H_2) : opH2(norm 3) <-> norm 6, begge h_1 = -2 |
|    Ortogonale kanter (-36)     : 32 + 32 til P24, 8 + 8 internt, 0 kryss |
|    Kantoverlevelse ved opHalf  : 68 bevart, 40 brutt, 0 nye falske       |
|    40-strålers union           : 188 kanter, fortsatt eksakt 24 K_4      |
+--------------------------------------------------------------------------+
```

## Filer

| Fil | Rolle |
| :--- | :--- |
| `Peres24L12HalfTwist.lean` | `6` kjerne-sjekkede teoremer i `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` |
| `verify_peres24_l12_halftwist.py` | Uavhengig `0`-flyttalls og `0`-divisjons kontroll over alle `40` strålene |
| `SHA256SUMS.txt` | `SHA-256` kontrollsummer for de tre filene over |

## Kontroll

```text
python3 -B verify_peres24_l12_halftwist.py
lean Peres24L12HalfTwist.lean
sha256sum -c SHA256SUMS.txt
```
