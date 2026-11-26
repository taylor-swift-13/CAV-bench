No blocking issues.

Note: final `coqc` on `proof_manual.v` and `goal_check.v` required removing compiled `.vo/.vos/.vok/.glob/.aux` artifacts from two other same-name CAV case directories because bare `Require Import p001_separate_paren_groups` becomes ambiguous under `-R examples SimpleC.EE`.
