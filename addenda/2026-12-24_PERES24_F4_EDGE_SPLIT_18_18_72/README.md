# Tillegg 2026-12-24: Eksakt `F_4`-kantspalting `18 + 18 + 72 = 108` for `Peres-24` og de to duale `24`-cellene

Dette tillegget står ved siden av `2026-12-24_KALAI_HANNER_AND_F4_24CELL` og `2026-12-24_PERES24_LINEAR_MIN_HAMMING_6` uten å røre noen av de frosne eller tidligere forseglede filene.

**Modulen formaliserer i fritt-stående `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` den eksakte kant-spaltingen av de `108` ortogonale diameter-kantene i `Peres-24` mellom de to duale `24`-cellene i `F_4`: `18 + 18 + 72 = 108`, og avviser den naive gjetningen `36 + 36 + 36 = 108`.**

```text
+--------------------------------------------------------------------------+
|  PERES-24  ·  F_4 TO-CELLERS KANTSPALTING  (18 + 18 + 72 = 108)          |
|    Primær 24-celle (A u Be u Bo, norm^2=4) : 12 stråler -> 18 kanter     |
|    Dual 24-celle   (C1 u C2 u C3, norm^2=2): 12 stråler -> 18 kanter     |
|    Indre struktur  (begge celler)          : eksakt 3 x K_4 (0 kryss)    |
|    Tverr-graf      (primær <-> dual)       : 72 kanter (6-regulær todelt)|
|    Per motsatt tetrade                     : eksakt 2 ortogonale naboer  |
|    24-celle vinkelspektrum (24 hjørner)    : 1 + 1 + 8 + 8 + 6 = 24      |
|    Sum                                     : 18 + 18 + 72 = 108 (!= 36x3)|
+--------------------------------------------------------------------------+
```

## Hvorfor `18 + 18 + 72` og ikke `36 + 36 + 36`

Inne i den primære `24`-cellen `A u Be u Bo` står ingen stråle fra `A` ortogonalt på `Be` eller `Bo` (`dot = +-2`), og ingen stråle fra `Be` står ortogonalt på `Bo` (`dot = +-2`). Dermed er den indre grafen nøyaktig tre adskilte `K_4`-klikker med `3 * 6 = 18` kanter. Det samme gjelder `C1 u C2 u C3` (`18` kanter). Hele to tredeler av `Peres-24`-kantene (`72` av `108`) krysser altså mellom de to duale `24`-cellene i en `6`-regulær todelt graf der hver stråle treffer nøyaktig to ortogonale naboer i hver av de tre motsatte tetradene.

## Filer

| Fil | Rolle |
| :--- | :--- |
| `Peres24F4EdgeSplit.lean` | `5` kjerne-sjekkede teoremer i `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` |
| `verify_peres24_f4_edge_split.py` | Fritt-stående `0`-flyttalls og `0`-divisjons kontroll av `18 + 18 + 72 = 108` og vinkel-spektrene |
| `SHA256SUMS.txt` | `SHA-256` kontroll-summer for de tre filene over |

## Kontroll

```text
python3 -B verify_peres24_f4_edge_split.py
lean Peres24F4EdgeSplit.lean
sha256sum -c SHA256SUMS.txt
```
