## Issues

1. `symexec` initially failed at the `for` loop in `verify_20260617_17281120697_p063_fibfib.c` with `Lack of assertions in some paths for the loop`.
Resolution:
Added a predicate-first loop invariant tying `a`, `b`, `c` to `fibfib(i-3)`, `fibfib(i-2)`, `fibfib(i-1)`.

2. The first loop invariant revision dropped the live local `next`, and `symexec` then failed with `cannot find the program variable next(335) in assertion`.
Resolution:
Added `has_permission(&next)` to the loop invariant, following the local-variable pattern from `tutorial/T4-symbolic-execution.md` and `QCP_examples/QCP_demos_LLM/sll_auto.c`.

3. The next generated VC exposed that the invariant had not preserved the original input bound `n < 100`, making the loop-step safety proof too weak.
Resolution:
Strengthened the invariant with `0 <= n@pre && n@pre < 100`, regenerated the VC files, and regenerated `p063_fibfib_proof_manual.v`.

4. The regenerated manual obligations were all lightweight witness proofs:
`p063_fibfib_safety_wit_11`, `p063_fibfib_safety_wit_12`, `p063_fibfib_entail_wit_2`, and the four return witnesses.
Resolution:
Proved them in `p063_fibfib_proof_manual.v` using `pre_process`, pure arithmetic, `fibfib_step`, `problem_63_spec_base_{0,1,2}`, `problem_63_spec_of_fibfib`, and `store_int_undef_store_int`.

## References Read

- `QCP_examples/LLM_bench/Algorithms/house_robber/house_robber.c`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/sll_auto.c`
- `tutorial/T4-symbolic-execution.md`
- `SeparationLogic/examples/QCP_demos_LLM/sll_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/sll_merge_rel_proof_manual.v`

## Final Audit

- `bash SeparationLogic/examples/CAV/verify_20260617_17281120697_p063_fibfib/run_audit.sh` returned `0`.
- Case-local `.aux` files and the case Coq-directory `.tmp` backups were removed after success.
- Residual `logs/.tmp` is an environment-created busy Codex synthetic mount and was not removable from inside the sandbox.
