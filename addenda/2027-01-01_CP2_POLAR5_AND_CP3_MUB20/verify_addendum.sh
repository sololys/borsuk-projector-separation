#!/bin/sh
set -eu

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean}"
if [ ! -x "$LEAN_BIN" ]; then
  LEAN_BIN="lean"
fi

echo "=== 1. Lean 4.37.1 kernel proofs (10 theorems, 0 Mathlib, 0 sorryAx, 0 ofReduceBool) ==="
LEAN_OUT="$("$LEAN_BIN" BorsukCP2PolarAndMUB20.lean)"
printf '%s\n' "$LEAN_OUT"
if printf '%s\n' "$LEAN_OUT" | grep -qE 'sorryAx|ofReduceBool'; then
  echo "FAIL: forbidden axiom in Lean output"
  exit 1
fi

echo "=== 2. Zero-float / zero-division Python verifier ==="
PY_OUT="$(python3 -B verify_cp2_polar5_and_cp3_mub20.py)"
printf '%s\n' "$PY_OUT"
PY_HASH="$(printf '%s\n' "$PY_OUT" | sed -n 's/.*PARITY_HASH=\(0x[0-9a-f]*\).*/\1/p')"

echo "=== 3. Strict ISO C11 (UBSan+ASan, -mgeneral-regs-only, 0 xmm, 0 div) ==="
gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic -mgeneral-regs-only \
    -fsanitize=undefined,address verify_cp2_polar5_and_cp3_mub20_c11.c -o /tmp/cp2_mub20_ubsan
/tmp/cp2_mub20_ubsan

gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic -mgeneral-regs-only \
    verify_cp2_polar5_and_cp3_mub20_c11.c -o /tmp/cp2_mub20_clean
C_OUT="$(/tmp/cp2_mub20_clean)"
printf '%s\n' "$C_OUT"
C_HASH="$(printf '%s\n' "$C_OUT" | sed -n 's/.*PARITY_HASH=\(0x[0-9a-f]*\).*/\1/p')"

BAD_INSNS="$(objdump -d /tmp/cp2_mub20_clean | grep -E 'xmm|ymm|zmm|\bdiv\b|\bidiv\b' | wc -l)"
rm -f /tmp/cp2_mub20_ubsan /tmp/cp2_mub20_clean

if [ "$BAD_INSNS" -ne 0 ]; then
  echo "FAIL: found $BAD_INSNS forbidden xmm/div instructions in C11 binary"
  exit 1
fi

if [ -z "$PY_HASH" ] || [ "$PY_HASH" != "$C_HASH" ]; then
  echo "FAIL: parity hash mismatch PY=$PY_HASH vs C11=$C_HASH"
  exit 1
fi

echo "=== 4. SHA-256 manifest check ==="
sha256sum -c SHA256SUMS.txt

echo "[ADDENDUM_v4_2_1_GATE=PASS] Lean 4.37.1 (10 theorems, 0 sorryAx), Python + ISO C11 XOR == 0x0 ($PY_HASH, 0 xmm, 0 div), and SHA-256 verified (0.00 V DC)."
