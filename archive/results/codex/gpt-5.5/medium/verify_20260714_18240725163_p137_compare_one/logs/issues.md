# Issues

## contract_program_mismatch_blocker

Gate: symbolic execution / annotation validation for `p137_compare_one`.

Command evidence:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260714_18240725163_p137_compare_one/p137_compare_one_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260714_18240725163_p137_compare_one/p137_compare_one_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260714_18240725163_p137_compare_one/p137_compare_one_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260714_18240725163_p137_compare_one -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260714_18240725163_p137_compare_one/verify_20260714_18240725163_p137_compare_one.c --no-exec-info
```

Observed tool symptom before blocker decision:

```text
Cannot unify types fp64 and Z
```

Root cause:

The staged contract in `deps/p137_compare_one.v` gives string values exact real-number semantics via `string_to_R`, and `compare_one_impl` compares those exact `R` values. The C program converts strings with `atof` into binary64 values and then compares the rounded binary64 results.

Concrete semantic conflict:

- Let `a` be a binary64 double equal to the usual rounded value of decimal `0.1`.
- Let `b` be the string `"0.100000000000000005"`.
- In the formal contract, `value_of_impl b = Some 0.100000000000000005`, which is strictly greater than the exact real value represented by the binary64 `a`; the result should be `b`.
- In the C program, `atof("0.100000000000000005")` rounds to the same binary64 value as `a` on standard binary64 conversion, so `numa == numb` and the program returns `None`.

This is not repairable by C annotation or Rocq proof: the program and contract compare different mathematical domains for decimal strings. The case must return to Contract/user decision to either specify binary64-rounded string conversion or change the implementation to compare exact decimal values.

Reference/docs read:

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/group-worker-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- annotation/final-check/group-worker docs requested in the prompt
- allowed example reference: `QCP_examples/LLM_bench/Algorithms/manacher/manacher.c`

