# Issues

## Case
- name: p138_is_equal_to_sum_even
- target function: `p138_is_equal_to_sum_even`
- proof type: direct proof
- workspace: verify_20260702_21002725995_p138_is_equal_to_sum_even

## Program & spec summary
The program returns 1 iff `n%2==0 && n>=8` (sum of 4 positive even numbers),
otherwise 0. The staged deps spec is:
`problem_138_spec n r := r <> 0 <-> 8 <= n /\ n mod 2 = 0`.
Contract (Require/Ensure) and deps spec were already staged; not modified.
No internal annotations (Assert/Inv Assert) were needed (branch function, no loops).

## Symexec
- Ran symexec once; generated goal/proof_auto/proof_manual/goal_check.
- 7 safety witnesses (in proof_auto.v, QCP-auto, left as-is) + 3 return
  witnesses (in proof_manual.v, manual burden).

## Manual VC obligations (3 return witnesses)
- wit_1: `n_pre % 2 <> 0` -> `problem_138_spec n_pre 0`.
  `0 <> 0 <-> (8 <= n_pre /\ n_pre mod 2 = 0)` reduces to `~(...)` since
  `0 <> 0` is false; discharged by showing `n_pre mod 2 <> 0`.
- wit_2: `n_pre < 8 /\ n_pre % 2 = 0` -> `problem_138_spec n_pre 0`.
  Reduces to `~(8 <= n_pre /\ ...)`; `8 <= n_pre` contradicts `n_pre < 8`.
- wit_3: `n_pre >= 8 /\ n_pre % 2 = 0` -> `problem_138_spec n_pre 1`.
  `1 <> 0 <-> (...)` reduces to `8 <= n_pre /\ n_pre mod 2 = 0`;
  `8 <= n_pre` from hypothesis, `n_pre mod 2 = 0` bridged from `%`.

## Key issue: C `%` (Z.rem) vs spec `mod` (Z.mod)
- QCP symexec encodes C `%` as `Z.rem` (truncation toward zero): `-3 % 2 = -1`.
- Spec deps uses `Z.mod` (floored): `-3 mod 2 = 1`.
- They differ for negative operands, but agree on zero-ness for all integers.
- Resolution: bridged via `Z.rem_divide` / `Z.mod_divide` (both iff `(2 | n)`).
  No annotation change needed; handled purely in proof_manual.v.
- Reference examples consulted: QCP_demos_LLM/simple_arith/{abs,div_test}
  (entailment pattern: intros / split_pure_spatial || split_pures / Intros_p /
  cancel / dump_pre_spatial).

## Compile issues fixed
1. `intro _.` syntax error (this Coq version) -> replaced with named `intro Hne.`/`intro HB.`.
2. `exact Hge` failed: `Hge : n_pre >= 8` vs goal `8 <= n_pre` (Z.ge vs Z.le,
   propositionally equal but not definitionally) -> replaced with `lia.`.

## Final check
- proof_manual.v: no `Admitted`, no `Axiom` declaration (only the `Axioms`
  module name in an import line). Only 3 witness theorem proofs.
- deps/p138_is_equal_to_sum_even.v: only `problem_138_pre`/`problem_138_spec`
  math spec Definitions; no Admitted/Axiom.
- run_audit.sh: SUCCESS (source integrity + full symexec + coqc sequence).
- All 5 coqc steps (deps, goal, proof_auto, proof_manual, goal_check) pass.
