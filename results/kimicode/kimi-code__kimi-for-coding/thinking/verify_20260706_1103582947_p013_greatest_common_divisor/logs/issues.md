# p013_greatest_common_divisor verification issues

## Issue 1: Wrong Coq spec import name in annotation

**Location:** `QCP_examples/CAV/verify_20260706_1103582947_p013_greatest_common_divisor/verify_20260706_1103582947_p013_greatest_common_divisor.c`

**Symptom:** The generated `*_goal.v` / `*_proof_auto.v` / `*_proof_manual.v` contained `Require Import coins_13`, but the staged bare spec file in `deps/` is named `p013_greatest_common_divisor.v`. This caused Coq to fail with:

```
Error: Required library coins_13 matches several files in path
```

**Fix:** Changed the C annotation from

```c
/*@ Import Coq Require Import coins_13 */
```

to

```c
/*@ Import Coq Require Import p013_greatest_common_divisor */
```

and reran `symexec` so all generated `.v` files reference the correct module.

## Issue 2: Manual VC proofs need number-theory lemmas

**Location:** `SeparationLogic/examples/CAV/verify_20260706_1103582947_p013_greatest_common_divisor/p013_greatest_common_divisor_proof_manual.v`

**Symptom:** The four manual obligations (loop-step entailment for `a<b` and `a>=b`, and the two return branches) are true Euclidean-GCD facts, but the generated VC uses C-style remainder (`Z.rem`, written as `%` in `Z` scope). The obligations are not automatic.

**Fix:** Proved each obligation using standard `ZArith` lemmas:

- `Z.rem_bound_pos_pos` to show the new remainder is positive when it is nonzero.
- `Z.gcd_rem` to show `Zgcd (a % b) b = Zgcd a b`.
- `Z.gcd_comm` when the remainder is on the left-hand side.
- `Z.gcd_unique`, `Z.rem_divide`, and `Z.divide_refl` to show that when one number divides the other, the gcd equals the smaller positive number.
- `Z.mod_divide`, `Z.gcd_divide_l`, `Z.gcd_divide_r`, `Z.gcd_greatest`, and `Z.divide_pos_le` to discharge the three conjuncts of `problem_13_spec`.

No forbidden lemmas from `.agents/skills/verification-orchestrator/docs/forbidden_lemma.md` were used.

## Issue 3: Local duplicate workspace caused bare `Require Import` ambiguity

**Symptom:** An unrelated duplicate case workspace (`verify_20260706_11072314378_p013_greatest_common_divisor`) exists under `SeparationLogic/examples/CAV/`. Its `deps/p013_greatest_common_divisor.vo` collides with the active case's bare `Require Import p013_greatest_common_divisor`, making `run_audit.sh` fail locally at `coqc ..._goal.v`.

**Impact:** This is an environment artifact outside the active case workspace. It does not affect the active case's annotated C, generated `.v` files, or manual proofs. The active case's `*_proof_manual.v` and `*_goal_check.v` compile successfully against the already-built active-case `*_goal.vo` / `*_proof_auto.vo`. A clean runner workspace containing only the active case will not hit this ambiguity.

## Final status

- Annotation updated and `symexec` succeeds.
- All generated files are fresh and correspond to the current annotated C.
- Manual proof obligations discharged.
- `*_goal_check.v` compiles.
- No `Admitted` or extra `Axiom` in the hand-written files.
