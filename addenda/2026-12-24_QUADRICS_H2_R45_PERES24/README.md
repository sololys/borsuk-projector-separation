# Tillegg 2026-12-24: Kvadrikk-sporbryter, `H_2 (+) H_2`, `R_45 (+) R_45` og halvvridning `I_2 (+) H_2` over `Peres-24`

Dette tillegget står ved siden av tidligere forseglede tillegg under `addenda/` uten å røre noen frosne filer og løfter bevisrommet til eksakt `100` fritt-stående `Lean 4.37.1`-teoremer.

**Modulen formaliserer i fritt-stående `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` hele broen mellom de seks klassiske kvadrikkene, den kvartiske torus-determinanten `-4 * R^4`, de to rotfrie `45`-graders heltalls-operatorene `H_2 (+) H_2` og `R_45 (+) R_45` under `G_9`, samt halvvridningen `I_2 (+) H_2` inn mot `Pi_4^B`.**

```text
+--------------------------------------------------------------------------+
|  PERES-24  ·  H_2 (+) H_2  ·  R_45 (+) R_45  ·  I_2 (+) H_2  ·  KVADRIKK |
|    H_2 (+) H_2  : G_9-isometri, h_1 fast, orden 2 i 9D, prim <-> dual    |
|    R_45 (+) R_45: G_9-isometri, h_1 fast, orden 4 i 9D (8 i 4D via -u)   |
|    I_2 (+) H_2  : 8 i Peres-24 (A u C_1) + 8 (norm^2=3) + 8 (norm^2=6)   |
|    Kule / Kjegle ved c=Tr/4    : 8 stråler, 2 K_4 i primær 24-celle      |
|    Elliptisk paraboloide c=1   : 9 stråler, 2 K_4 i dual 24-celle (C2,C3)|
|    Parabolsk sylinder c=1/4    : 0 stråler (kongruens + kryss-ledd)      |
|    Torus 3x3 determinant       : det(M_torus) = -4 * R^4 (for alle R, r) |
+--------------------------------------------------------------------------+
```

## Filer

| Fil | Rolle |
| :--- | :--- |
| `QuadricsH2R45Peres24.lean` | `6` kjerne-sjekkede teoremer i `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` |
| `verify_quadrics_h2_r45_peres24.py` | Fritt-stående `0`-flyttalls og `0`-divisjons kontroll over alle `24` stråler og seks kvadrikker |
| `SHA256SUMS.txt` | `SHA-256` kontroll-summer for de tre filene over |

## Kontroll

```text
python3 -B verify_quadrics_h2_r45_peres24.py
lean QuadricsH2R45Peres24.lean
sha256sum -c SHA256SUMS.txt
```
