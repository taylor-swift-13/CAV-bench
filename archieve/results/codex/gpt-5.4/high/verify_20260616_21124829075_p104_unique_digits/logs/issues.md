## issues

- issue: initial symexec failure
  - command: `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260616_21124829075_p104_unique_digits/p104_unique_digits_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260616_21124829075_p104_unique_digits/p104_unique_digits_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260616_21124829075_p104_unique_digits/p104_unique_digits_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260616_21124829075_p104_unique_digits -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260616_21124829075_p104_unique_digits/verify_20260616_21124829075_p104_unique_digits.c --no-exec-info`
  - symptom: `Error: Lack of assertions in some paths for the loop!` at `QCP_examples/CAV/verify_20260616_21124829075_p104_unique_digits/verify_20260616_21124829075_p104_unique_digits.c:79:4`
  - evidence: `SeparationLogic/examples/CAV/verify_20260616_21124829075_p104_unique_digits/logs/agent_audit.log`

- issue: contract_program_mismatch_blocker
  - failure gate: bare spec in `SeparationLogic/examples/CAV/verify_20260616_21124829075_p104_unique_digits/deps/p104_unique_digits.v`
  - conflicting contract fragment:
    - `problem_104_spec (input output : list Z) : Prop :=`
    - `(forall x, In x output <-> In x input /\ only_odd_digits x) /\`
    - `Sorted Z.le output /\`
    - `NoDup output`
  - conflicting executable behavior:
    - `p104_unique_digits` filters elements with `has_only_odd_digits_int(current)` into `data[output_size]`
    - then calls `sort_int_array(data, output_size, x_size, 1)`
    - there is no deduplication step anywhere in the executable C
  - concrete counterexample:
    - choose `input_l = [1; 1]`
    - `problem_104_pre(input_l)` holds because both elements satisfy `0 < n < INT_MAX`
    - `has_only_odd_digits_int(1)` returns nonzero, so the executable writes both `1`s to the output prefix
    - `sort_int_array` only sorts; its contract preserves `Permutation` of the written prefix, so the resulting `output_l` is still `[1; 1]`
    - therefore the executable semantics require duplicate `1`s to remain in the result
    - but the bare spec additionally requires `NoDup output`
  - why annotation/proof cannot repair it:
    - runner audit enforces source integrity on both the executable C and all function contracts in `verify_20260616_21124829075_p104_unique_digits.c`
    - staged deps under `SeparationLogic/examples/CAV/verify_20260616_21124829075_p104_unique_digits/deps/` are read-only
    - so this case cannot be fixed by adding annotations, helper lemmas, or manual proof; it needs either:
      - Contract change: drop/relax `NoDup output`, or
      - Program change: add deduplication logic to the executable C

- references consulted
  - `QCP_examples/QCP_demos_LLM/majorityElement.c`
  - `QCP_examples/QCP_demos_LLM/sortArray.c`
  - `QCP_examples/LLM_bench/Algorithms/sliding_window_maximum/sliding_window_maximum.c`
  - QCP official skills/docs required by the runner prompt

Final Result: Fail
