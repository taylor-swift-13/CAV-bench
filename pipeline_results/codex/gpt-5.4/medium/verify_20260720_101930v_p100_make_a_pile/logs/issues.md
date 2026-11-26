## contract_program_mismatch_blocker

- failure_gate: manual VC after successful `symexec`
- affected_witnesses:
  - `p100_make_a_pile_entail_wit_1`
  - `p100_make_a_pile_return_wit_1`
- key_paths:
  - `QCP_examples/CAV/verify_20260720_101930v_p100_make_a_pile/verify_20260720_101930v_p100_make_a_pile.c`
  - `SeparationLogic/examples/CAV/verify_20260720_101930v_p100_make_a_pile/p100_make_a_pile_goal.v`
  - `SeparationLogic/examples/CAV/verify_20260720_101930v_p100_make_a_pile/p100_make_a_pile_proof_manual.v`
- symptom:
  - The staged function contract is written as `/*@ With l ... Ensure ... IntArray::full(data, n, l) ... */`.
  - After `symexec`, QCP generates VCs where `l` is universally quantified in witnesses such as `p100_make_a_pile_entail_wit_1` and `p100_make_a_pile_return_wit_1`.
  - `p100_make_a_pile_entail_wit_1` requires proving, before the loop starts and with no antecedent facts about `l`, that `Zlength(l) = n_pre` and `forall k, 0 <= k < n_pre -> Znth k l 0 = n_pre + 2 * k`.
  - This is impossible for an arbitrary universally quantified `l`.
- why_this_is_contract_vs_program:
  - The C program deterministically allocates an array and fills it with `n + 2*i`.
  - The standard QCP style for output arrays is existential, e.g. `Ensure exists l, IntArray::full(__return, n, l) ...`, as seen in official examples such as:
    - `QCP_examples/QCP_demos_LLM/kmp_rel.c`
    - `QCP_examples/QCP_demos_human/kmp_rel.c`
  - With the current staged contract shape, the generated VCs require the program to satisfy the postcondition for every `l`, not merely to produce some `l` with the required contents.
  - No annotation strengthening or manual Rocq proof can manufacture those missing facts about an arbitrary `l`; the contract itself must be changed from universal-style `With l` to existential output style.
- attempted_work:
  - Added a loop invariant using an existential prefix witness; `symexec` succeeded, but return VC remained impossible because the function post witness `l` was unconstrained.
  - Refined the loop invariant to track the post witness directly; `symexec` still succeeded, but loop-entry entailment then became impossible because the contract provides no initial facts about `l`.
  - Backed up regenerated artifacts under `SeparationLogic/examples/CAV/verify_20260720_101930v_p100_make_a_pile/.tmp/` before the second `symexec` rerun, per workflow.
- command_evidence:
  - `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260720_101930v_p100_make_a_pile/verify_20260720_101930v_p100_make_a_pile.c --no-exec-info`
    - succeeded after loop invariant fixes
  - Manual proof compile exposed the witness-shape issue after inspecting the regenerated `p100_make_a_pile_goal.v`
- required_next_action:
  - Return this case to Contract/user decision.
  - Replace the staged postcondition shape with an existential output-list contract, then rerun verify from annotation/symexec.

Final Result: Fail
