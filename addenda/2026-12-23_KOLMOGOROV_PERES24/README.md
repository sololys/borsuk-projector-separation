# Tillegg 2026-12-23: Kolmogorov-veggen for de 24 Peres-strålene

Dette tillegget står ved siden av `v3.0` og rører ingen av de frosne filene.

**De 24 strålene i `Z^9` kan ikke projiseres til åtte dimensjoner med kvadrert tap under `4/3`, og `4/3` treffes eksakt.**

```text
+----------------------------------------------------------------------+
|  d_8^2(Z_24)  = 4/3     metrikk G_9 = diag(1,1,1,2,2,2,2,2,2)        |
|  d_8^2(Q_24)  = 1/12    Q = z/4, de normaliserte sporløse projektorene |
|  vitne m* = (2,0,0,0,1,1,1,-1,0),  |m*|^2 = 12,  nivåene -4 og +4    |
|  12 punkter på hvert nivå, 3 <z,m*>^2 = 4 |m*|^2 for alle 24         |
+----------------------------------------------------------------------+
```

## Argumentet

* **Rammeoperator:** Summen av `z z^T G_9` over de 24 punktene er nøyaktig `32 I_9`. Da gjelder `sum <z_i, m>^2 = 32 |m|^2` for alle `m`.
* **Nedre grense:** Gjennomsnittet over 24 punkter er `32/24 = 4/3`. Minst ett punkt taper derfor minst `4/3` mot enhver hyperplan-normal.
* **Affin forskyvning:** Summen av alle `z_i` er null. Da er `sum (<z_i, m> - a)^2 = 32 |m|^2 + 24 a^2`, så å flytte planet fra origo hjelper ikke.
* **Treff:** Normalen `m*` gir nivåene `-4` og `+4`, og `16/12 = 4/3`.

## Filer

| Fil | Rolle |
| :--- | :--- |
| `KolmogorovPeres24.lean` | Åtte teoremer i `Lean 4.37.1` uten Mathlib, `sorry` eller `native_decide` |
| `verify_kolmogorov_peres24.py` | Eksakt heltallskontroll av rammeoperator, null middelverdi og vitnet |
| `SHA256SUMS.txt` | Sjekksummer for de tre filene over |

## Kontroll

```text
python3 -B verify_kolmogorov_peres24.py
lean KolmogorovPeres24.lean
sha256sum -c SHA256SUMS.txt
```

Lean-modulen viser koordinattabellen mot strålene (`ztab_matches_rays`), null middelverdi, rammeidentiteten for alle heltall `m_0` til `m_8`, nedre grense `4/3`, og vitnet. Aksiomene er `propext`, `Classical.choice` og `Quot.sound`.

## Grense

* **Nivå:** `L0` over heltall for utsagnet i Lean. Overgangen til reelle `m` er en polynomidentitet som holder for alle heltall og dermed for alle reelle verdier, og den er ikke egen Lean-setning.
* **Mengde:** Resultatet gjelder de 24 strålene og lineære eller affine underrom. Det er et eksakt tap for en endelig mengde.
* **Åpent:** Dette løser ikke Borsuks problem. Generell `b(R^8)` og eksakt `b(Y_{D_1})` mellom `4` og `7` står fortsatt åpne.
* **Bilde mot bevis:** Koblingen mellom Kolmogorov-bredde og Borsuk-fargetall er en analogi, ikke en implikasjon (`INSPIRED_BY != IMPLEMENTS != PROVES`).
