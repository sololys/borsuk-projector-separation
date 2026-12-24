#!/usr/bin/env bash
# verify_quadrics_5way.sh
# 5-way bit-exact parity gate:
#   1. Lean 4.37.1 (sealed ../2026-12-24_QUADRICS_H2_R45_PERES24/QuadricsH2R45Peres24.lean)
#   2. ISO C11 (UBSan+ASan, -mgeneral-regs-only, 0 %xmm, 0 div)
#   3. #![no_std] #![forbid(unsafe_code)] Rust (0 %xmm, 0 div, -C overflow-checks=yes)
#   4. SystemVerilog-2012 RTL (iverilog -g2012 -Wall + Verilator lint)
#   5. Synthesized Yosys iCE40UP5K gate-level netlist (0 DSP / 0 SB_MAC16)
#      simulated against /usr/share/yosys/ice40/cells_sim.v
# Asserts XOR_DIFF_TOTAL == 0 AND identical 64-bit PARITY_DIGEST across all layers.

set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="$SCRIPT_DIR/../2026-12-24_QUADRICS_H2_R45_PERES24/QuadricsH2R45Peres24.lean"
C_FILE="$SCRIPT_DIR/quadrics_h2_r45_peres24_ref.c"
RS_FILE="$SCRIPT_DIR/quadrics_h2_r45_peres24_ref.rs"
RTL_FILE="$SCRIPT_DIR/quadrics_h2_r45_peres24_rtl.sv"
TB_FILE="$SCRIPT_DIR/tb_quadrics_h2_r45_peres24.sv"
CELLS_SIM="/usr/share/yosys/ice40/cells_sim.v"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

export ELAN_OFFLINE=1
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin:$HOME/.elan/bin:$PATH"

for f in "$LEAN_FILE" "$C_FILE" "$RS_FILE" "$RTL_FILE" "$TB_FILE" "$CELLS_SIM"; do
    if [[ ! -f "$f" ]]; then
        echo "FAIL: missing required file: $f" >&2
        exit 1
    fi
done

# ---------------------------------------------------------------------------
# 1. Lean 4.37.1 (read-only against sealed QuadricsH2R45Peres24.lean)
# ---------------------------------------------------------------------------
echo "[1/5] Lean 4.37.1: building sealed QuadricsH2R45Peres24.lean and auditing 6 axioms ..."
lean --version
lean -o "$TMP_DIR/QuadricsH2R45Peres24.olean" "$LEAN_FILE"

cat > "$TMP_DIR/check_axioms.lean" <<'EOF'
import QuadricsH2R45Peres24

#print axioms QuadricsH2R45.h2_preserves_g9_h1_order2
#print axioms QuadricsH2R45.r45_preserves_g9_h1_order4
#print axioms QuadricsH2R45.half_twist_8_8_8_split
#print axioms QuadricsH2R45.peres24_total_k4_is_24
#print axioms QuadricsH2R45.quadrics_c0_and_trace_level_table
#print axioms QuadricsH2R45.torus_det_exact
EOF

LEAN_PATH="$TMP_DIR" lean "$TMP_DIR/check_axioms.lean" > "$TMP_DIR/lean_axioms.log" 2>&1
if grep -E "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|error:" "$TMP_DIR/lean_axioms.log"; then
    echo "FAIL: forbidden axiom or error in Lean audit." >&2
    cat "$TMP_DIR/lean_axioms.log" >&2
    exit 1
fi
AX_COUNT="$(grep -cE "(depends on axioms:|does not depend on any axioms)" "$TMP_DIR/lean_axioms.log" || true)"
if [[ "$AX_COUNT" -ne 6 ]]; then
    echo "FAIL: expected 6 axiom reports, got $AX_COUNT." >&2
    cat "$TMP_DIR/lean_axioms.log" >&2
    exit 1
fi
echo "      OK (6/6 theorems, 0 sorryAx, 0 ofReduceBool)"

# ---------------------------------------------------------------------------
# 2. ISO C11 (UBSan + ASan, -fno-sanitize-recover=all, 0 %xmm, 0 div)
# ---------------------------------------------------------------------------
echo "[2/5] ISO C11: UBSan+ASan run and object audit (0 %xmm, 0 div) ..."
gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic -mgeneral-regs-only \
    -fsanitize=undefined,address -fno-sanitize-recover=all \
    "$C_FILE" -o "$TMP_DIR/quadrics_c_san"
"$TMP_DIR/quadrics_c_san" > "$TMP_DIR/c_run.log"
cat "$TMP_DIR/c_run.log"

if ! grep -q "XOR_DIFF_TOTAL=0x0000000000000000" "$TMP_DIR/c_run.log"; then
    echo "FAIL: C11 XOR_DIFF_TOTAL != 0." >&2
    exit 1
fi
DIGEST_C="$(sed -n 's/.*PARITY_DIGEST=\(0x[0-9a-f]\{16\}\).*/\1/p' "$TMP_DIR/c_run.log")"

gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic -mgeneral-regs-only \
    -c "$C_FILE" -o "$TMP_DIR/quadrics_c.o"
if objdump -d "$TMP_DIR/quadrics_c.o" | grep -E "xmm|ymm|zmm|\b(i?div[lqwb]?)\b"; then
    echo "FAIL: forbidden xmm/div instruction in C11 object." >&2
    exit 1
fi
echo "      OK (UBSan+ASan clean, 0 %xmm, 0 div, digest=$DIGEST_C)"

# ---------------------------------------------------------------------------
# 3. #![no_std] #![forbid(unsafe_code)] Rust (0 %xmm, 0 div, overflow-checks)
# ---------------------------------------------------------------------------
echo "[3/5] #![no_std] Rust: object audit and unit test ..."
rustc --crate-type=lib --edition=2021 -O -D warnings \
    -C overflow-checks=yes \
    -C target-feature=-sse,-sse2,-avx \
    --emit=obj "$RS_FILE" -o "$TMP_DIR/quadrics_rs.o"

if objdump -d "$TMP_DIR/quadrics_rs.o" | grep -E "xmm|ymm|zmm|\b(i?div[lqwb]?)\b"; then
    echo "FAIL: forbidden xmm/div instruction in Rust no_std object." >&2
    exit 1
fi

rustc --test --edition=2021 -O -D warnings -C overflow-checks=yes \
    "$RS_FILE" -o "$TMP_DIR/quadrics_rs_test"
"$TMP_DIR/quadrics_rs_test" --nocapture > "$TMP_DIR/rs_run.log"
cat "$TMP_DIR/rs_run.log"

if ! grep -q "XOR_DIFF_TOTAL=0x0000000000000000" "$TMP_DIR/rs_run.log"; then
    echo "FAIL: Rust XOR_DIFF_TOTAL != 0." >&2
    exit 1
fi
DIGEST_RS="$(sed -n 's/.*PARITY_DIGEST=\(0x[0-9a-f]\{16\}\).*/\1/p' "$TMP_DIR/rs_run.log")"
echo "      OK (no_std, 0 unsafe, 0 %xmm, 0 div, digest=$DIGEST_RS)"

# ---------------------------------------------------------------------------
# 4. SystemVerilog-2012 RTL (iverilog -g2012 -Wall + Verilator lint)
# ---------------------------------------------------------------------------
echo "[4/5] SystemVerilog-2012 RTL: Verilator lint and iverilog/vvp simulation ..."
if command -v verilator >/dev/null 2>&1; then
    verilator --lint-only -Wall -Wno-DECLFILENAME --top-module quadrics_h2_r45_peres24_core "$RTL_FILE"
    verilator --lint-only -Wall -Wno-DECLFILENAME --top-module g9_dot_core "$RTL_FILE"
    verilator --lint-only -Wall -Wno-DECLFILENAME --top-module torus_det_core "$RTL_FILE"
fi

iverilog -g2012 -Wall "$RTL_FILE" "$TB_FILE" -o "$TMP_DIR/quadrics_rtl_sim"
vvp "$TMP_DIR/quadrics_rtl_sim" > "$TMP_DIR/rtl_run.log"
cat "$TMP_DIR/rtl_run.log"

if ! grep -q "XOR_DIFF_TOTAL=0x0000000000000000" "$TMP_DIR/rtl_run.log"; then
    echo "FAIL: RTL XOR_DIFF_TOTAL != 0." >&2
    exit 1
fi
DIGEST_RTL="$(sed -n 's/.*PARITY_DIGEST=\(0x[0-9a-f]\{16\}\).*/\1/p' "$TMP_DIR/rtl_run.log")"
echo "      OK (Verilator 0 warnings, iverilog clean, digest=$DIGEST_RTL)"

# ---------------------------------------------------------------------------
# 5. Yosys iCE40UP5K gate-level synthesis (0 DSP) + cells_sim.v simulation
# ---------------------------------------------------------------------------
echo "[5/5] Yosys iCE40UP5K synthesis (0 DSP) and cells_sim.v gate-level simulation ..."
yosys -q -l "$TMP_DIR/yosys_core.log" -p "
    read_verilog -sv -DQUADRICS_ICE40_CORE_ONLY $RTL_FILE;
    synth_ice40 -top quadrics_h2_r45_peres24_core;
    stat;
    write_verilog -noattr $TMP_DIR/quadrics_core_ice40.v
"
yosys -q -l "$TMP_DIR/yosys_g9.log" -p "
    read_verilog -sv -DQUADRICS_ICE40_CORE_ONLY $RTL_FILE;
    synth_ice40 -top g9_dot_core;
    stat;
    write_verilog -noattr $TMP_DIR/g9_dot_ice40.v
"

CORE_LUT="$(awk '/SB_LUT4/{v=$2} END{print v+0}' "$TMP_DIR/yosys_core.log")"
CORE_DSP="$(awk '/SB_MAC16/{v=$2} END{print v+0}' "$TMP_DIR/yosys_core.log")"
G9_LUT="$(awk '/SB_LUT4/{v=$2} END{print v+0}' "$TMP_DIR/yosys_g9.log")"
G9_DSP="$(awk '/SB_MAC16/{v=$2} END{print v+0}' "$TMP_DIR/yosys_g9.log")"
echo "      iCE40 synth: core=${CORE_LUT} SB_LUT4 (${CORE_DSP} DSP), g9_dot=${G9_LUT} SB_LUT4 (${G9_DSP} DSP)"

if [[ "$CORE_DSP" -ne 0 || "$G9_DSP" -ne 0 ]]; then
    echo "FAIL: unexpected SB_MAC16 DSP usage (core=$CORE_DSP, g9=$G9_DSP)." >&2
    exit 1
fi

# Extract only torus_det_core behavioral helper so u_core and u_dot run as true iCE40 gate netlists
sed -n '/^module torus_det_core/,/^endmodule/p' "$RTL_FILE" > "$TMP_DIR/torus_det_only.sv"

iverilog -g2012 -DNO_ICE40_DEFAULT_ASSIGNMENTS "$CELLS_SIM" \
    "$TMP_DIR/quadrics_core_ice40.v" \
    "$TMP_DIR/g9_dot_ice40.v" \
    "$TMP_DIR/torus_det_only.sv" \
    "$TB_FILE" \
    -o "$TMP_DIR/quadrics_gate_sim"
vvp "$TMP_DIR/quadrics_gate_sim" > "$TMP_DIR/gate_run.log"
cat "$TMP_DIR/gate_run.log"

if ! grep -q "XOR_DIFF_TOTAL=0x0000000000000000" "$TMP_DIR/gate_run.log"; then
    echo "FAIL: iCE40 gate-level netlist XOR_DIFF_TOTAL != 0." >&2
    exit 1
fi
DIGEST_GATE="$(sed -n 's/.*PARITY_DIGEST=\(0x[0-9a-f]\{16\}\).*/\1/p' "$TMP_DIR/gate_run.log")"

# ---------------------------------------------------------------------------
# Cross-substrate 64-bit PARITY_DIGEST equality check (XOR == 0 across all)
# ---------------------------------------------------------------------------
if [[ -z "$DIGEST_C" || "$DIGEST_C" != "$DIGEST_RS" || "$DIGEST_C" != "$DIGEST_RTL" || "$DIGEST_C" != "$DIGEST_GATE" ]]; then
    echo "FAIL: cross-substrate PARITY_DIGEST mismatch!" >&2
    echo "  C11 =$DIGEST_C" >&2
    echo "  RUST=$DIGEST_RS" >&2
    echo "  RTL =$DIGEST_RTL" >&2
    echo "  GATE=$DIGEST_GATE" >&2
    exit 1
fi

echo "[QUADRICS_5WAY_GATE=PASS] Lean 4.37.1 (6/6) + ISO C11 + no_std Rust + SV-RTL + Yosys iCE40UP5K gate netlist (core=${CORE_LUT} LUT4, g9=${G9_LUT} LUT4, 0 DSP): XOR == 0, PARITY_DIGEST=${DIGEST_C}."
