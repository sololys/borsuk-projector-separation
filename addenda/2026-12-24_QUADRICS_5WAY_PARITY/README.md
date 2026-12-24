# Tillegg 2026-12-24: Fem-veis `XOR == 0`-paritet for `QuadricsH2R45Peres24`

Dette tillegget står side om side med tidligere forseglede tillegg under `addenda/` uten å endre én eneste byte i de `SHA-256`-frosne rot-filene (`Zenodo 10.5281/zenodo.25592427`) eller i det forseglede tillegget `2026-12-24_QUADRICS_H2_R45_PERES24`.

```text
+----------------------------------------------------------------------------+
|  QUADRICS H_2 / R_45 / I_2 (+) H_2  ·  FEM-VEIS PARITET  ·  XOR == 0       |
|    Lag 1 (L0)  : Lean 4.37.1 (6/6 teoremer, 0 sorryAx, 0 ofReduceBool)     |
|    Lag 2 (C11) : ISO C11 UBSan+ASan (-mgeneral-regs-only, 0 %xmm, 0 div)   |
|    Lag 3 (Rust): #![no_std] #![forbid(unsafe_code)] (0 %xmm, 0 div)        |
|    Lag 4 (RTL) : SystemVerilog-2012 (Verilator 0 warn, iverilog -g2012)    |
|    Lag 5 (FPGA): Yosys iCE40UP5K (1708 + 1911 SB_LUT4, 0 DSP, cells_sim.v) |
|    Felles segl : PARITY_DIGEST = 0x60300a8e0dbdfee5 (XOR == 0 på alle lag) |
+----------------------------------------------------------------------------+
```

## Verifiserte lag og maskinkode-tall

| Lag | Kilde / verktøy | Resultat | Maskin- og syntesekrav |
| :--- | :--- | :--- | :--- |
| `1. Lean 4.37.1` | `../2026-12-24_QUADRICS_H2_R45_PERES24/QuadricsH2R45Peres24.lean` | `6/6` teoremer | `0 Mathlib`, `0 sorryAx`, `0 ofReduceBool` |
| `2. ISO C11` | `quadrics_h2_r45_peres24_ref.c` (`gcc 12.2.0`) | `XOR = 0x0`, `0x60300a8e0dbdfee5` | `UBSan+ASan`, `-mgeneral-regs-only`, `0 %xmm`, `0 div` |
| `3. #![no_std] Rust` | `quadrics_h2_r45_peres24_ref.rs` (`rustc 1.63.0`) | `XOR = 0x0`, `0x60300a8e0dbdfee5` | `0 unsafe`, `-C overflow-checks=yes`, `0 %xmm`, `0 div` |
| `4. SV-2012 RTL` | `quadrics_h2_r45_peres24_rtl.sv` + `tb_quadrics_h2_r45_peres24.sv` | `XOR = 0x0`, `0x60300a8e0dbdfee5` | `Verilator 0 warnings`, `iverilog 11.0 -g2012 -Wall` |
| `5. Yosys iCE40` | `synth_ice40` + `/usr/share/yosys/ice40/cells_sim.v` | `XOR = 0x0`, `0x60300a8e0dbdfee5` | `core = 1708 SB_LUT4`, `g9_dot = 1911 SB_LUT4`, `0 DSP` |

## Arkitektur-rettinger gjort for benk- og silisiumparitet

- **Skift-muks uten multiplikator for `s = 4 / norm4`:** I `quadrics_h2_r45_peres24_core` erstattes ti `16x16`-produkter med ren `scale_by_s`-skiftmuks over `{1, 2, 4}`, og `opHalf`-normen beregnes direkte ved `x^2 + y^2 + 2(z^2 + w^2)` uten ekstra multiplikatorer.
- **`Icarus Verilog 11.0` + `cells_sim.v`-renhet:** Flat `1D`-lagring uten `continue` i løkker, kontinuerlige bit-uttrekk uten `always_comb`-advarsler, og `-DNO_ICE40_DEFAULT_ASSIGNMENTS` ved portnivå-simulering mot `cells_sim.v`.
- **Felles `64`-bits `PARITY_DIGEST`:** Alle fire kjørbare lag blander samtlige `24` `lift9`-vektorer, `opH2`, `opR45`, `opHalf`-normer, `slice_mask`, alle `576` `G_9`-indreprodukter, `10` kvadrikk-snitt og `100` torus-determinanter inn i samme `0x60300a8e0dbdfee5`.

## Filer og kontroll

- `quadrics_h2_r45_peres24_ref.c`: Flyttalls- og divisjonsfri `ISO C11`-referanse.
- `quadrics_h2_r45_peres24_ref.rs`: `#![no_std]` `#![forbid(unsafe_code)]` Rust-referanse.
- `quadrics_h2_r45_peres24_rtl.sv`: Syntetiserbar `SystemVerilog-2012` RTL (`quadrics_h2_r45_peres24_core`, `g9_dot_core` og `torus_det_core`).
- `tb_quadrics_h2_r45_peres24.sv`: Felles testbenk for både atferds-RTL og syntetisert `Yosys iCE40` portnivå-nettliste.
- `verify_quadrics_5way.sh`: Komplett fem-veis port-skript i `/tmp` med `0` endringer i roten.
- `SHA256SUMS.txt`: `SHA-256` kontroll-summer for tillegget.

```text
bash addenda/2026-12-24_QUADRICS_5WAY_PARITY/verify_quadrics_5way.sh
make verify
```
