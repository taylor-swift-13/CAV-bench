# Issues

- No contract/program mismatch was found for `p144_simplify`.
- The current workspace has an external Coq loadpath pollution issue: the exact `coqc` commands that include `-R examples SimpleC.EE` see both
  `SeparationLogic/examples/CAV/verify_20260710_10013532401_p143_words_in_sentence/deps/string_bridge.vo`
  and
  `SeparationLogic/examples/CAV/verify_20260710_10024210005_p144_simplify/deps/string_bridge.vo`.
- Because `deps/p144_simplify.v` and `p144_simplify_goal.v` use bare `Require Import string_bridge.`, those exact local commands become ambiguous in this workspace.
- The case artifacts themselves were validated successfully with an equivalent narrowed loadpath that includes only the active case deps, the active case logic directory, and `examples/QCP_demos_LLM`.
- `p144_simplify_proof_manual.v` has no remaining `Admitted` and no top-level `Axiom`.
