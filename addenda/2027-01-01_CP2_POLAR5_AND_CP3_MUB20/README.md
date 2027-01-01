# Tillegg 2027-01-01 `v4.2.1`: Lukkede dekker `b(CP^2) >= 5`, arvet `b(CP^3) >= 7`, volumvegg `m >= 7`, `20`-`MUB` `25/52`-vitne og `15D` stram ramme

Dette daterte tillegget står side om side med de `38` SHA-256-frosne rotfilene i [`borsuk-projector-separation`](../../README.md) uten å endre én eneste byte i tidligere forseglede filer.

```text
+---------------------------------------------------------------------------+
| ADDENDUM v4.2.1 (2027-01-01) // 0 FLOAT · 0 DIV · 0 MATHLIB · 0 SORRYAX   |
+---------------------------------------------------------------------------+
| POLAR-LINJE CP^2 : lukket dekke pa L_x = S^2 tom for F_1 -> k >= 5        |
| POLAR-LINJE X_3  : lukket dekke pa x^perp = S^1 tom for F_1 -> k >= 4     |
| ISOMETRI-ARV     : Y_{D_1} <= X_4 <= X_5, CP^3 -> b(X_5), b(CP^3) >= 7    |
| VOLUMVEGG (t>1/2): forall m >= 7, 2^(m-1) + 1 > m^2 (CP^6: 65 > 49)       |
| 16-MUB PA CP^3   : B0..B3 mot B4 -> eksakt 1/4 overlap (< 1/2)            |
| 20-MUB GRENSE    : (0, 0, 1, 1) -> 6 uavgjorte ved 1/2, 0 strenge treff   |
| 20-MUB DOD-SONE  : u_* = (2, -1, 2, 2), ||u_*||^2 = 13 -> 25/52 < 1/2     |
| 15D STRAM RAMME  : sum <Z(v_j), E_k><Z(v_j), E_l> = 16 ||E_k||^2 delta    |
| 5-BASE-MOTVEKTOR : max = 11/25 = 0.44 -> 7220 < 7500 (< 1/4 + sqrt(3/80)) |
+---------------------------------------------------------------------------+
```

## Innhold og kontroll

* [`BorsukCP2PolarAndMUB20.lean`](BorsukCP2PolarAndMUB20.lean) — `10` frittstående `Lean 4.37.1`-teoremer (`0 Mathlib`, `0 sorryAx`, `0 Lean.ofReduceBool`, `0` globale `axiom`): ikke-vakuøs polar-linje-induksjon over lukkede dekker (`isClosed`, `cl`, `strictDiam`, `5 <= k` på `CP^2`, `4 <= k` på `X_3`), kontinuerlig isometrisk inklusjons-arv (`7 <= k` på `X_4`, `X_5`, `CP^3`), universell induksjon for Fubini–Study-volumveggen `∀ m >= 7, m^2 < 2^(m-1) + 1`, eksakte divisjonsfrie `Z[i]^4`-bevis med lengdevakter for alle `5 x 4 = 20` `MUB`-stråler mot `(0, 0, 1, 1)` og død-sone-strålen `u_* = (2, -1, 2, 2)` (`25 / 52 < 1/2`), full `15 x 15` 2-design ramme-identitet `16 ||E_k||_F^2 delta_{kl}` i `H_0(C^4)` (`||Z(v)||_F^2 = 12`), samt eksakt rasjonal fem-base-motvektor (`11/25 = 0,44`, `7 220 < 7 500`) mot den fortegnsløse skranken `1/4 + sqrt(3/80)`.
* [`verify_cp2_polar5_and_cp3_mub20.py`](verify_cp2_polar5_and_cp3_mub20.py) — AST-ren `0-float` og `0-div` Python-verifikator med deterministisk `64`-bits `FNV-1a` `PARITY_HASH`.
* [`verify_cp2_polar5_and_cp3_mub20_c11.c`](verify_cp2_polar5_and_cp3_mub20_c11.c) — streng `ISO C11` (`-mgeneral-regs-only`, `UBSan + ASan`, `0 %xmm`, `0 div/idiv`) med bit-eksakt `XOR == 0x0` mot Python.
* [`verify_addendum.sh`](verify_addendum.sh) og [`SHA256SUMS.txt`](SHA256SUMS.txt) — samlet lokal kontrollport.

## Evidensgrense (`INSPIRED_BY != IMPLEMENTS != PROVES`)

* **Bevist i `L0`:** Ikke-vakuøs polar-linje-reduksjon `b(CP^2) >= 5` (gitt klassisk Lusternik–Schnirelmann for lukkede dekker på `S^2`), `b(X_3) >= 4`, inklusjons-arven `b(X_5) >= 7` og `b(CP^3) >= 7` fra `b(Y_{D_1}) = 7`, volumveggen `2^(m-1) + 1 > m^2` for alle `m >= 7` (kun rene kuler med `t > 1/2`), full `15D` 2-design ramme-identitet (`16 ||E_k||_F^2`), rasjonal fem-base-motvektor til `1/4 + sqrt(3/80)` (ekte fem-base ramme-gulv ligger ved `(10 + sqrt(10)) / 30 ~ 0,4387`), samt at verken `16` eller `20` kanoniske `MUB`-kuler dekker `CP^3` ved `t > 1/2`.
* **Fortsatt i `HOLD` (`0,00 V DC`):** Eksakt `b(CP^2)` i `{5, 6, 7, 8, 9}`, eksakt `N_ball(CP^2, t > 1/2)` i `{6, 7, 8, 9}`, eksakt `b(X_3)` i `{4, 5, 6}`, globalt `9D`-dekke for `X_4`, eksistens eller ikke-eksistens av skjeve `16`-kule-dekker på `CP^3`, og generell `BORSUK_8D` for vilkårlige ikke-glatte kropper i `4 <= d <= 8`.

```bash
sh verify_addendum.sh
```
