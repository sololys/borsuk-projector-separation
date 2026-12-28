# Tillegg 2026-12-28 `v4.0`: Eksakt `b(Y_{D_1}) = 7` og skjev `9`-kule-lukking `b(CP^2) <= 9` i `R^8`

Dette daterte tillegget står side om side med de `SHA-256`-frosne rot-filene og tidligere tillegg under `addenda/` uten å endre én eneste byte i tidligere forseglede filer, og legger til `11` nye fritt-stående `Lean 4.37.1`-teoremer.

**Både eksakt `b(Y_{D_1}) = 7` på Clifford-torusen og steget fra `10` ned til `9` for komplekse qutriter `CP^2` i `R^8` er lukket i ren heltalls-matematikk uten flyttall.**

```text
+----------------------------------------------------------------------------+
|  ADDENDUM v4.0  ·  2026-12-28  ·  0 FLOAT  ·  0 DIV  ·  XOR == 0x0         |
|    Y_{D_1} (Clifford) : b(Y_{D_1}) = 7 eksakt                              |
|      Nedre grense     : 6*m + 3 <= k*m på C_{2m+1} * C_{2m+1} -> k >= 7    |
|      Øvre grense      : 7 akse-rette kvadrater bredde 3/7 -> sin^2(pi/14)  |
|    CP^2 i R^8 (qutrit): 5 <= b(CP^2) <= 9 (lukker 10 -> 9)                 |
|      9 stråler Z[i]^3 : koordinater <= 10, 101/200 > 1/2, d_F^2 <= 20400/  |
|                         10201 < 2 via 3D kompleks Lagrange + Schur         |
|      3-karts tre      : 8 302 løvblad, 259 beskåret, 0 uavklarte (depth 25)|
|      Felles segl      : PARITY_HASH = 0xd74b0b459a2dd3cc (Python == C11)   |
+----------------------------------------------------------------------------+
```

## Filer i tillegget

| Fil | Rolle |
| :--- | :--- |
| [`BorsukYD1Exact7.lean`](BorsukYD1Exact7.lean) | `6` kjerne-sjekkede teoremer i `Lean 4.37.1` med `0` `Mathlib`, `0` `sorryAx` og `0` `ofReduceBool` for `b(Y_{D_1}) = 7` |
| [`BorsukCP2NineBalls.lean`](BorsukCP2NineBalls.lean) | `5` kjerne-sjekkede teoremer i `Lean 4.37.1` for `3 x 3` Gram-Parseval, boks-sunnhet, disk-beskjæring, to-veis deling og `9` stråler i `Z[i]^3` |
| [`verify_yd1_and_cp2_borsuk.py`](verify_yd1_and_cp2_borsuk.py) | `AST`-ren `0`-flyttalls og `0`-divisjons verifikator for `Y_{D_1}` og `8 302`-blads `3`-karts sertifikat for `CP^2` |
| [`verify_cp2_9balls_c11.c`](verify_cp2_9balls_c11.c) | Streng `ISO C11` i `int64_t` uten `__int128`, `UBSan`, `ASan`, `0` `xmm` og `0` `div`, bit-eksakt `XOR == 0x0` mot Python |
| [`ADDENDUM_v4_0_YD1_EXACT7_AND_CP2_9BALLS_NO.pdf`](ADDENDUM_v4_0_YD1_EXACT7_AND_CP2_9BALLS_NO.pdf) | Datert norsk `v4.0`-tillegg i `XeLaTeX` med kilde [`ADDENDUM_v4_0_YD1_EXACT7_AND_CP2_9BALLS_NO.tex`](ADDENDUM_v4_0_YD1_EXACT7_AND_CP2_9BALLS_NO.tex) |
| [`ADDENDUM_v4_0_YD1_EXACT7_AND_CP2_9BALLS_EN.pdf`](ADDENDUM_v4_0_YD1_EXACT7_AND_CP2_9BALLS_EN.pdf) | Datert engelsk `v4.0`-tillegg i `XeLaTeX` med kilde [`ADDENDUM_v4_0_YD1_EXACT7_AND_CP2_9BALLS_EN.tex`](ADDENDUM_v4_0_YD1_EXACT7_AND_CP2_9BALLS_EN.tex) |
| [`verify_addendum.sh`](verify_addendum.sh) | Samlet kontroll-skript over `Lean 4.37.1`, Python, `ISO C11` og `SHA-256` |
| [`SHA256SUMS.txt`](SHA256SUMS.txt) | `SHA-256` kontroll-summer for tillegget |

## Kontroll og grense

```text
sh addenda/2026-12-28_YD1_EXACT7_AND_CP2_9BALLS/verify_addendum.sh
make verify
```

Tillegget lukker de to konkrete `8D`-mangfoldighetene `Y_{D_1}` og `CP^2` på `L0` og `L1` under `INSPIRED_BY != IMPLEMENTS != PROVES`, mens vilkårlige begrensede mengder i `4 <= d <= 8`, eksakt `b(CP^2)` mellom `5` og `9`, og fysiske målinger forblir åpne i `HOLD` ved `0,00 V`.
