# Issues

- Added a loop invariant for prefix sum/product semantics. The invariant tracks `sum == prefix_sum(lv, i)`, `product == prefix_product(lv, i)`, bounds on `i`, unchanged input ownership, and output array ownership.
- VC checking found `p008_sum_product_return_wit_1` initially lacked a usable non-null result fact after the loop. Fixed by adding `out != 0` to the loop invariant and rerunning symexec.
- The first proving scratch round blocked because `p008_sum_product_goal.vo` was stale after symexec refreshed `p008_sum_product_goal.v`. Recompiled the goal before validating the handoff proof.
- Manual proofs were completed for five witnesses: `safety_wit_5`, `safety_wit_6`, `entail_wit_1`, `entail_wit_2`, and `return_wit_1`.
- Reference material used: `QCP_examples/QCP_demos_LLM/sum.c`, `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`, and the required QCP skill documents.
- Final audit: `bash SeparationLogic/examples/CAV/verify_20260618_11225727303_p008_sum_product/run_audit.sh` returned 0 with `[audit] SUCCESS`.
