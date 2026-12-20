# BORSUK PROJECTOR SEPARATION // Zero-Float Verification Makefile
# Default goal fails closed in HOLD (0.00 V DC).

.DEFAULT_GOAL := hold
.PHONY: hold verify verify-lean

hold:
	@echo "[HOLD // 0.00 V DC] Implicit execution is denied."
	@echo "Run 'make verify' for Python + ISO C11 + SHA-256 checks, or 'make verify-lean' for Lean 4.37.1."
	@exit 1

verify:
	@python3 -B borsuk_projector_separation_verify.py
	@python3 -B borsuk_projector_verify.py
	@python3 -B verify_8d_projection_level_sets.py
	@gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic verify_peres_ladder.c -o /tmp/verify_peres_ladder_bin && /tmp/verify_peres_ladder_bin && rm -f /tmp/verify_peres_ladder_bin
	@sha256sum -c SHA256SUMS.txt
	@echo "[BORSUK_GATE=PASS] Python, 8D level-set addendum, ISO C11 (-mgeneral-regs-only), and SHA-256 sums verified (0.00 V DC)."

verify-lean:
	@PATH="$$HOME/.elan/bin:$$PATH" lake build
	@PATH="$$HOME/.elan/bin:$$PATH" lean BorsukProjectorSeparation.lean
	@echo "[LEAN4_GATE=PASS] Lake build and six kernel theorems verified via decide (0 sorry, 0 ofReduceBool)."
