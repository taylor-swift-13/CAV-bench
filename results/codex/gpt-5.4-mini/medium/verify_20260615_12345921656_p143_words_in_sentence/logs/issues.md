# Issues

Case: `verify_20260615_12345921656_p143_words_in_sentence`

Status: blocked

## Summary

The generated VC set contains a semantic mismatch that prevents completion of the manual proof.

## What was fixed

- Added the missing annotation structure in `QCP_examples/CAV/verify_20260615_12345921656_p143_words_in_sentence/verify_20260615_12345921656_p143_words_in_sentence.c`.
- Regenerated the QCP artifacts successfully with `linux-binary/symexec`.
- Proved `proof_of_is_prime_len_entail_wit_1` in `p143_words_in_sentence_proof_manual.v`.

## Blocker

The theorem `is_prime_len_return_wit_1` in
`SeparationLogic/examples/CAV/verify_20260615_12345921656_p143_words_in_sentence/p143_words_in_sentence_goal.v`
is stated as:

```coq
forall (len_pre: Z) (composite: Z) (j: Z) (len: Z),
  ...
|--
  " (1 = (prime_len_flag (len_pre))) "
```

`len_pre` is unconstrained by the hypotheses, so the conclusion is not derivable for arbitrary values of `len_pre`. This is not a missing proof tactic issue; it is a generated VC shape problem / contract mismatch that requires revisiting the specification or the VC generation.

## Audit

- `bash SeparationLogic/examples/CAV/verify_20260615_12345921656_p143_words_in_sentence/run_audit.sh`
- Result: nonzero exit
- Final audit message: `proof_manual still has obligations`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260615_12345921656_p143_words_in_sentence/coq/generated/p143_words_in_sentence_proof_manual.v`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260615_12345921656_p143_words_in_sentence/logs/agent_last_message_20260615_123459.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
