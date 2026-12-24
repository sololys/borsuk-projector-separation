#!/usr/bin/env sh
# Offline Lean 4.37.1 verification of all 17 core theorems across 3 interface
# locks (PublicApi.lean: 12, PublicApiTammes.lean: 4, PublicApiKolmogorov.lean: 1).
# Uses a temporary /tmp build directory so the frozen root and sealed addenda stay untouched.
set -eu

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd)"
OUT="/tmp/borsuk_public_api_olean_$$"
trap 'rm -rf "$OUT"' EXIT
mkdir -p "$OUT"

export ELAN_OFFLINE=1
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin:$HOME/.elan/bin:$PATH"
LAKE_LIB="$REPO_ROOT/.lake/build/lib/lean"
if [ -d "$LAKE_LIB" ]; then
  export LEAN_PATH="$OUT:$LAKE_LIB"
else
  export LEAN_PATH="$OUT"
fi

lean --version

# Build the 6 required root modules in topological order if not already cached in .lake
for mod in \
  BorsukProjectorSeparation \
  BorsukObliqueProjectionBarrier \
  BorsukDualCapsAndWalshSlice \
  BorsukLorentzAndCliffordClosure \
  BorsukGrunbaumMemoryAndSkew \
  BorsukPfaffSO3AndSkewClosure
do
  if [ -f "$LAKE_LIB/${mod}.olean" ] && [ ! "$REPO_ROOT/${mod}.lean" -nt "$LAKE_LIB/${mod}.olean" ]; then
    continue
  fi
  lean -o "$OUT/${mod}.olean" "$REPO_ROOT/${mod}.lean"
done

# Build all 7 dated addenda modules into temporary LEAN_PATH
lean -o "$OUT/KolmogorovPeres24.olean"          "$REPO_ROOT/addenda/2026-12-23_KOLMOGOROV_PERES24/KolmogorovPeres24.lean"
lean -o "$OUT/TammesAndNoncentralDkappa.olean"  "$REPO_ROOT/addenda/2026-12-24_TAMMES_AND_NONCENTRAL_DKAPPA/TammesAndNoncentralDkappa.lean"
lean -o "$OUT/KalaiHannerAnd24Cell.olean"       "$REPO_ROOT/addenda/2026-12-24_KALAI_HANNER_AND_F4_24CELL/KalaiHannerAnd24Cell.lean"
lean -o "$OUT/Peres24LinearMinHamming6.olean"   "$REPO_ROOT/addenda/2026-12-24_PERES24_LINEAR_MIN_HAMMING_6/Peres24LinearMinHamming6.lean"
lean -o "$OUT/Peres24F4EdgeSplit.olean"         "$REPO_ROOT/addenda/2026-12-24_PERES24_F4_EDGE_SPLIT_18_18_72/Peres24F4EdgeSplit.lean"
lean -o "$OUT/ParitySwitchD5D9.olean"           "$REPO_ROOT/addenda/2026-12-24_PARITY_SWITCH_D5_D9/ParitySwitchD5D9.lean"
lean -o "$OUT/QuadricsH2R45Peres24.olean"       "$REPO_ROOT/addenda/2026-12-24_QUADRICS_H2_R45_PERES24/QuadricsH2R45Peres24.lean"

check_lock() {
  file="$1"
  expected="$2"
  log="$OUT/${file}.log"
  if ! lean "$SCRIPT_DIR/$file" > "$log" 2>&1; then
    echo "[PUBLIC_API_FAIL] Lean failed on $file:" >&2
    cat "$log" >&2
    exit 1
  fi
  if grep -E "sorryAx|ofReduceBool|error:" "$log"; then
    echo "[PUBLIC_API_FAIL] Forbidden axiom or error in $file." >&2
    cat "$log" >&2
    exit 1
  fi
  count="$(grep -cE "(depends on axioms:|does not depend on any axioms)" "$log" || true)"
  if [ "$count" -ne "$expected" ]; then
    echo "[PUBLIC_API_FAIL] $file: expected $expected axiom reports, got $count." >&2
    cat "$log" >&2
    exit 1
  fi
  echo "--- $file ($count/$expected OK) ---"
  grep -E "(depends on axioms:|does not depend on any axioms)" "$log"
}

check_lock PublicApi.lean 12
check_lock PublicApiTammes.lean 4
check_lock PublicApiKolmogorov.lean 1

echo "[PUBLIC_API_GATE=PASS] 17/17 core theorems checked across 12 direct + 1 transitive Lean 4.37.1 modules (12 + 4 + 1, 0 sorryAx, 0 ofReduceBool, 0 root mutations)."
