# Borsuk-projektor-separasjon: `5D`, `8D` og `9D` uten flyttall

[`Orcid 0009-0006-0431-6637`](https://orcid.org/0009-0006-0431-6637) · [`DOI 10.5281/zenodo.25427606`](https://doi.org/10.5281/zenodo.25427606) · [`Lisens CC-BY-4.0`](LICENSE) · [`sololys`](https://github.com/sololys) · [`lila`](https://github.com/sololys/lila)

Dette rommet samler alle bevis-filene for projektor-stigen i `5D`, `8D` og `9D` flatt på ett sted.

**Arbeidet avgjør ikke det åpne `Borsuk`-vinduet fra dimensjon 4 til 8, men skiller fortegns-tap, likevekts-spenning og farge-tvang eksakt uten flyttall.**

```text
+-------------------------------------------------------------------------+
|  BORSUK PROJECTOR SEPARATION  ·  0.00 V DC  ·  0 FLOAT  ·  CC-BY-4.0    |
+------------------------------------+------------------------------------+
|  5D  DODECAHEDRON  (Z[phi])        |  9D  PERES 24 RAYS  (Z^9, G_9)     |
|  20 vertices  ·  12 face normals   |  24 rays  ·  108 edges  ·  24 K_4  |
|  6-part cover: d_F^2 <= 16/9 < 2   |  rank(R) = 99  ·  dim ker R^T = 9  |
|  D_6 simplex: 8/5 < 16/9 < 2       |  alpha(G) = 5  ·  chi(G) = 5 < 10  |
|  Cross-mult: 72 < 80 < 90          |  G_9 = diag(1,1,1,2,2,2,2,2,2)     |
+------------------------------------+------------------------------------+
|  8D  QUADRIC SLICE  H=(1,1,-1,-1)  |  LEAN 4.37.1 KERNEL CERTIFICATE    |
|  16 rays  ·  56 edges  ·  12 K_4   |  6 theorems via kernel decide      |
|  rank(R_8D) = 52 · dim ker R^T = 4 |  0 sorryAx  ·  0 ofReduceBool      |
|  chi(G_8D) = 4 < 10                |  propext · Classical.choice · Quot |
+------------------------------------+------------------------------------+
```

## Innhold i mappen

Alle kjørbare bevis, trykte artikler og kilde-filer ligger side om side i topp-nivået her.

| Fil | Språk og rolle |
| :--- | :--- |
| [`BorsukProjectorSeparation.lean`](BorsukProjectorSeparation.lean) | Frittstående `Lean 4.37.1`-bevis med 6 kjerne-sjekkede teoremer |
| [`borsuk_projector_separation_verify.py`](borsuk_projector_separation_verify.py) | Ren `Python`-sjekk for `5D`, `8D`, `9D` og fire skille-vitner uten flyttall |
| [`borsuk_projector_verify.py`](borsuk_projector_verify.py) | Uavhengig `Python`-sjekk for `Peres`-stigen `5`, `8` og `9` |
| [`verify_8d_projection_level_sets.py`](verify_8d_projection_level_sets.py) | Kontroll av alle 276 `Peres`-par samt `8D` nivå-mengde-loven uten flyttall |
| [`verify_peres_ladder.c`](verify_peres_ladder.c) | Kjørbar `ISO C11`-sjekk uten flyttall og uten deling |
| [`TORJUSEN_BORSUK_PROJECTOR_STRESS_SEPARATION.pdf`](TORJUSEN_BORSUK_PROJECTOR_STRESS_SEPARATION.pdf) | Engelsk sær-artikkel om skille mellom fortegnstap og spenning |
| [`TORJUSEN_BORSUK_PROJECTOR_STRESS_SEPARATION.tex`](TORJUSEN_BORSUK_PROJECTOR_STRESS_SEPARATION.tex) | `LaTeX`-kilde til den engelske sær-artikkelen |
| [`PERES_LADDER_5_8_9_EN.pdf`](PERES_LADDER_5_8_9_EN.pdf) | Engelsk utgave av `Peres`-stigen `5`, `8` og `9` på `Zenodo` |
| [`PERES_LADDER_5_8_9_EN.tex`](PERES_LADDER_5_8_9_EN.tex) | `LaTeX`-kilde til den engelske `Peres`-utgaven |
| [`PERES_LADDER_5_8_9_NO.pdf`](PERES_LADDER_5_8_9_NO.pdf) | Norsk utgave av `Peres`-stigen `5`, `8` og `9` på `Zenodo` |
| [`PERES_LADDER_5_8_9_NO.tex`](PERES_LADDER_5_8_9_NO.tex) | `LaTeX`-kilde til den norske `Peres`-utgaven |
| [`lean-toolchain`](lean-toolchain) | Låst `Lean 4.37.1`-versjon for frakoblet `lake build` |
| [`lakefile.lean`](lakefile.lean) | Enkel pakke-definisjon uten eksterne avhengigheter |
| [`SHA256SUMS.txt`](SHA256SUMS.txt) | `SHA-256`-kontrollsummer over alle 18 filene i mappen |

## Kjør og etterprøv lokalt

Standardmålet i [`Makefile`](Makefile) hviler i `HOLD` ved `0,00 V` inntil du selv kaller en kontroll.

```bash
# Standardmål hviler trygt i HOLD (0.00 V DC, exit 1):
make

# Kjør Python, ISO C11 (-mgeneral-regs-only) og SHA-256-kontroll:
make verify

# Kjør full Lean 4.37.1 kjernekontroll av alle 6 teoremene:
make verify-lean
```

## Opphav i åpen historikk

Denne frittstående samlingen formaliserer og bygger videre på heltalls-konstruksjonen som først ble forankret offentlig i `Appendiks A` i `Bind XX` i [`sololys/skrivevaerelset`](https://github.com/sololys/skrivevaerelset/blob/8814006f8c5d24908bb4350f42a7908a1b9ca611/03_FERDIGE_BOKER_PDF/BIND_XX_PRAESENS_NON_GENERATUR_MONOGRAFI.pdf) ved `8814006` under `DOI 10.5281/zenodo.25421194` og i `C11`-verifikatoren i [`sololys/ky-rox-public-demonstrators`](https://github.com/sololys/ky-rox-public-demonstrators/blob/5805b4377f5d60430cc4b50a531c1ddea157cc55/L2_GATE/bind_xx_praesens_non_generatur.h) ved `5805b43`.

## Grense og ansvar

Dette er et avgrenset bevisrom på `L0` og `L1` under `INSPIRED_BY != IMPLEMENTS != PROVES` uten fysisk myndighet.

Se [`LICENSE`](LICENSE) og [`NOTICE`](NOTICE) for full rettighets-grense under `CC-BY-4.0`.

Forfatter er Marius Egerhei Torjusen i Risør, Norge.
