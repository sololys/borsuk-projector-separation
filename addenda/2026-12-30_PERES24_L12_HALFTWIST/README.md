# Tillegg 2026-12-30: Felles `L = 12`-løft av `Peres-24`, halvvridning `I_2 (+) H_2` og fire ikke-tetradiske spenninger

Dette tillegget står side om side med tidligere forseglede tillegg under `addenda/` uten å røre noen frosne rotfiler.

**Modulen formaliserer i fritt-stående `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` det divisjonsfrie `L = 12`-løftet som samler alle `40` strålene fra `Peres-24` og halvvridningen `I_2 (+) H_2` på én felles 9D-sfære under `G_9`, samt eksakt kantspalting `18 + 18 + 72 = 108`, kantoverlevelse `68` av `108`, fargetall `chi = 5`, `0` trekanter i de to `C_4 + C_4`-skallene og fire 16-kanters ikke-tetradiske likevektsspenninger (`rank = 175`, `dim ker = 13`).**

```text
+--------------------------------------------------------------------------+
|  PERES-24  ·  L = 12  ·  I_2 (+) H_2  ·  U_40 (188 KANTER, DIM KER 13)   |
|    Primær/dual kantspalting    : 18 (P-P) + 18 (D-D) + 72 (P-D) = 108    |
|    Felles 9D-sfære (40 stråler): <z, z>_{G_9} = 108 (24 + 8 + 8)         |
|    Tvilling-symmetri (H_2+H_2) : opH2(norm 3) <-> norm 6, begge h_1 = -2 |
|    Indre skall og anker        : C_4 + C_4 (0 K_3), 12 + 12 anker i P24  |
|    Kantoverlevelse ved opHalf  : 68 bevart, 40 brutt, 0 nye falske       |
|    Grafdata for U_40           : 188 kanter, 24 K_4, chi = 5, alpha = 11 |
|    Spenning (0 float, F_11/Q)  : rank 99 -> 137 -> 175, dim ker 9 -> 13  |
|    4 nye 16-kanters spenninger : produktvekter {+2,+4,-3} per C_4-ring   |
+--------------------------------------------------------------------------+
```

## Filer

| Fil | Rolle |
| :--- | :--- |
| `Peres24L12HalfTwist.lean` | `9` kjerne-sjekkede teoremer i `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` |
| `verify_peres24_l12_halftwist.py` | Uavhengig `0`-flyttalls, `0`-divisjons og `0`-modulo kontroll inkludert `F_11`-stivhetsrang |
| `SHA256SUMS.txt` | `SHA-256` kontrollsummer for de tre filene over |

## Kontroll

```text
python3 -B verify_peres24_l12_halftwist.py
lean Peres24L12HalfTwist.lean
sha256sum -c SHA256SUMS.txt
```
