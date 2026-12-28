# Tillegg 2026-12-28 `v4.1`: Alle `SU(3)`-baner `O_\lambda <= 9` i `R^8` og kule-grense `N_ball(CP^2, t > 1/2) >= 6`

Dette daterte tillegget står side om side med de `SHA-256`-frosne rot-filene og tidligere tillegg under `addenda/` uten å endre én eneste byte i tidligere forseglede filer, og legger til `10` nye fritt-stående `Lean 4.37.1`-teoremer.

**Hver eneste ikke-null koadjungert `SU(3)`-bane `O_\lambda` i `R^8` faller til høyst ni biter gjennom én ren heltalls-identitet uten Birkhoff og von Neumann, mens ren kule-dekning av `CP^2` med overlapp over `1/2` møter en hard vegg ved seks kuler.**

```text
+----------------------------------------------------------------------------+
|  ADDENDUM v4.1  ·  2026-12-28  ·  0 FLOAT  ·  0 DIV  ·  XOR == 0x0         |
|    SU(3)-baner O_lambda i R^8 : b(O_lambda) <= 9 for alle lambda != 0      |
|      Topp-identitet   : 3*(-l3)*(l1 - l2)*m11 + (l2 - l3)^2*m33 + ...      |
|      Bunn-speil       : 3*l1*(l2 - l3)*m33 + (l1 - l2)^2*m11 + ...         |
|      Frobenius-sprang : 10201*(Tr - Tr_min) >= 3*(-l3)*(l1 - l2)*D > 0     |
|    Kule-grense CP^2   : N_ball(CP^2, t > 1/2) >= 6 (vindu {6, 7, 8, 9})    |
|      Midtpunkt-linje  : w = u1 + u2 bommer begge kuler pa L_w = w^perp     |
|      Bessel pa S^2    : ingen kule tar motpoler -> k - 2 >= 4 -> k >= 6    |
|    Felles segl        : PARITY_HASH = 0x1ecb715605e4f5ef (Python == C11)   |
+----------------------------------------------------------------------------+
```

## Filer i tillegget

| Fil | Rolle |
| :--- | :--- |
| [`SU3OrbitsAndCP2BallLower.lean`](SU3OrbitsAndCP2BallLower.lean) | `10` kjerne-sjekkede teoremer i `Lean 4.37.1` med `0` `Mathlib`, `0` `sorryAx` og `0` `ofReduceBool` for alle `SU(3)`-baner `O_\lambda <= 9` og midtpunkt-grensen `k >= 6` |
| [`verify_su3_orbits_and_midpoint.py`](verify_su3_orbits_and_midpoint.py) | `AST`-ren `0`-flyttalls og `0`-divisjons verifikator over `90` `SU(3)`-tilfeller, `66` midtpunkt-par og `594` motpol-prøver |
| [`verify_su3_orbits_and_midpoint_c11.c`](verify_su3_orbits_and_midpoint_c11.c) | Streng `ISO C11` i `int64_t` uten `__int128`, `UBSan`, `ASan`, `0` `xmm` og `0` `div`, bit-eksakt `XOR == 0x0` mot Python |
| [`ADDENDUM_v4_1_SU3_ORBITS_AND_CP2_BALL_LOWER_NO.pdf`](ADDENDUM_v4_1_SU3_ORBITS_AND_CP2_BALL_LOWER_NO.pdf) | Datert norsk `v4.1`-tillegg i `XeLaTeX` med kilde [`ADDENDUM_v4_1_SU3_ORBITS_AND_CP2_BALL_LOWER_NO.tex`](ADDENDUM_v4_1_SU3_ORBITS_AND_CP2_BALL_LOWER_NO.tex) |
| [`ADDENDUM_v4_1_SU3_ORBITS_AND_CP2_BALL_LOWER_EN.pdf`](ADDENDUM_v4_1_SU3_ORBITS_AND_CP2_BALL_LOWER_EN.pdf) | Datert engelsk `v4.1`-tillegg i `XeLaTeX` med kilde [`ADDENDUM_v4_1_SU3_ORBITS_AND_CP2_BALL_LOWER_EN.tex`](ADDENDUM_v4_1_SU3_ORBITS_AND_CP2_BALL_LOWER_EN.tex) |
| [`verify_addendum.sh`](verify_addendum.sh) | Samlet kontroll-skript over `Lean 4.37.1`, Python, `ISO C11` og `SHA-256` |
| [`SHA256SUMS.txt`](SHA256SUMS.txt) | `SHA-256` kontroll-summer for tillegget |

## Kobling til tillegg `v4.0` og grense

Tillegget bygger direkte på de ni verifiserte strålene i [`../2026-12-28_YD1_EXACT7_AND_CP2_9BALLS/BorsukCP2NineBalls.lean`](../2026-12-28_YD1_EXACT7_AND_CP2_9BALLS/BorsukCP2NineBalls.lean) med `10 201 * |<u, w>|^2 >= ||u||^2 * ||w||^2`.

```text
sh addenda/2026-12-28_SU3_ORBITS_AND_CP2_BALL_LOWER/verify_addendum.sh
make verify
```

Tillegget lukker hele familien av koadjungerte `SU(3)`-baner i `R^8` til høyst ni biter og låser kule-dekning av `CP^2` til vinduet `6 <= N_ball <= 9` under `INSPIRED_BY != IMPLEMENTS != PROVES`, mens vilkårlige begrensede mengder i `4 <= d <= 8`, eksakt `b(CP^2)` mellom fem og ni, og fysiske målinger forblir åpne i `HOLD` ved `0,00 V`.
