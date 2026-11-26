# issues

## Issue 1: stale Coq import name in active C

- Symptom: initial `coqc` on `p013_greatest_common_divisor_goal.v` failed with `Cannot find a physical path bound to logical path coins_13`.
- Root cause: the active C imported a non-existent Coq module name `coins_13`; the staged bare dep for this case is `deps/p013_greatest_common_divisor.v`.
- Fix:
  - changed the active C include to the repo-preferred bare include `#include "verification_stdlib.h"`;
  - changed the active Coq import away from `coins_13`.

## Issue 2: global bare-module collision on `p013_greatest_common_divisor`

- Symptom: after the first import fix, `goal.v`, `proof_auto.v`, and `proof_manual.v` failed with `Required library p013_greatest_common_divisor matches several files in path`.
- Root cause: another CAV workspace in the same mirror had already produced a different `deps/p013_greatest_common_divisor.vo`, so any later bare `Require Import p013_greatest_common_divisor.` became ambiguous.
- Fix:
  - added a case-local unique spec file:
    `SeparationLogic/examples/CAV/verify_20260706_0140181035_p013_greatest_common_divisor/p013_greatest_common_divisor_local_spec.v`
  - changed the active C import to the fully qualified unique logical path
    `SimpleC.EE.CAV.verify_20260706_0140181035_p013_greatest_common_divisor.p013_greatest_common_divisor_local_spec`;
  - re-ran symexec so regenerated files import the unique module;
  - updated `proof_manual.v` to import the same unique module.

## Proof work

- Discharged the four real manual witnesses in `p013_greatest_common_divisor_proof_manual.v`.
- Used `Z.gcd_rem`, `Z.rem_bound_pos`, `Z.rem_divide`, `Z.mod_divide`, `Z.gcd_unique`, `Z.gcd_divide_l`, `Z.gcd_divide_r`, and `Z.gcd_greatest`.
- Removed the aborted split-goal skeletons so `proof_manual.v` now contains only the four witness theorems.

## Reference files consulted

- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/gcd_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/exgcd_proof_manual.v`
