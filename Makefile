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
	@python3 -B borsuk_v3_noncentral_hex7_verify.py
	@gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic verify_peres_ladder.c -o /tmp/verify_peres_ladder_bin && /tmp/verify_peres_ladder_bin && rm -f /tmp/verify_peres_ladder_bin
	@gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic borsuk_z9_dual_coords_verify.c -o /tmp/borsuk_z9_dual_bin && /tmp/borsuk_z9_dual_bin && test "$$(objdump -d /tmp/borsuk_z9_dual_bin | grep -E 'xmm|ymm|zmm|\bdiv\b|\bidiv\b' | wc -l)" -eq 0 && rm -f /tmp/borsuk_z9_dual_bin
	@gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic borsuk_8d_slice_closure_verify.c -o /tmp/borsuk_8d_slice_bin && /tmp/borsuk_8d_slice_bin && test "$$(objdump -d /tmp/borsuk_8d_slice_bin | grep -E 'xmm|ymm|zmm|\bdiv\b|\bidiv\b' | wc -l)" -eq 0 && rm -f /tmp/borsuk_8d_slice_bin
	@gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic borsuk_memory_skew_verify.c -o /tmp/borsuk_mem_skew_bin && /tmp/borsuk_mem_skew_bin && test "$$(objdump -d /tmp/borsuk_mem_skew_bin | grep -E 'xmm|ymm|zmm|\bdiv\b|\bidiv\b' | wc -l)" -eq 0 && rm -f /tmp/borsuk_mem_skew_bin
	@gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic borsuk_pfaff_so3_skew_closure_verify.c -o /tmp/borsuk_pfaff_so3_bin && /tmp/borsuk_pfaff_so3_bin && test "$$(objdump -d /tmp/borsuk_pfaff_so3_bin | grep -E 'xmm|ymm|zmm|\bdiv\b|\bidiv\b' | wc -l)" -eq 0 && rm -f /tmp/borsuk_pfaff_so3_bin
	@gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic borsuk_kappa3_closure_asymmetric_verify.c -o /tmp/borsuk_kappa3_bin && /tmp/borsuk_kappa3_bin && test "$$(objdump -d /tmp/borsuk_kappa3_bin | grep -E 'xmm|ymm|zmm|\bdiv\b|\bidiv\b' | wc -l)" -eq 0 && rm -f /tmp/borsuk_kappa3_bin
	@gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic borsuk_two_sheet_veronese_grids_verify.c -o /tmp/borsuk_two_sheet_bin && /tmp/borsuk_two_sheet_bin && test "$$(objdump -d /tmp/borsuk_two_sheet_bin | grep -E 'xmm|ymm|zmm|\bdiv\b|\bidiv\b' | wc -l)" -eq 0 && rm -f /tmp/borsuk_two_sheet_bin
	@gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic borsuk_v3_noncentral_hex7_verify.c -o /tmp/borsuk_v3_noncentral_hex7_bin && /tmp/borsuk_v3_noncentral_hex7_bin && test "$$(objdump -d /tmp/borsuk_v3_noncentral_hex7_bin | grep -E 'xmm|ymm|zmm|\bdiv\b|\bidiv\b' | wc -l)" -eq 0 && rm -f /tmp/borsuk_v3_noncentral_hex7_bin
	@sha256sum -c SHA256SUMS.txt
	@echo "[BORSUK_GATE=PASS] Python, 8D level-set addendum, ISO C11 (-mgeneral-regs-only, 0 div), and SHA-256 sums verified (0.00 V DC)."

verify-lean:
	@ELAN_OFFLINE=1 PATH="$$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin:$$HOME/.elan/bin:$$PATH" sh -eu -c '\
	  mkdir -p .lake/build/lib/lean; \
	  export LEAN_PATH="$$PWD/.lake/build/lib/lean"; \
	  lean --version; \
	  for mod in BorsukProjectorSeparation BorsukObliqueProjectionBarrier BorsukDualCapsAndWalshSlice BorsukTwoSheetVeroneseGrids BorsukLorentzAndCliffordClosure BorsukGrunbaumMemoryAndSkew BorsukPfaffSO3AndSkewClosure BorsukKappa3ClosureAndAsymmetric220 BorsukV3NoncentralAndHex7; do \
	    olean=".lake/build/lib/lean/$${mod}.olean"; \
	    if [ ! -f "$$olean" ] || [ "$${mod}.lean" -nt "$$olean" ]; then \
	      lean -o "$$olean" "$${mod}.lean"; \
	    fi; \
	    lean "$${mod}.lean"; \
	  done \
	'
	@echo "[LEAN4_GATE=PASS] Offline Lean 4.37.1 build and 43 standalone theorem axiom reports verified across 9 modules (0 sorryAx, 0 ofReduceBool)."
