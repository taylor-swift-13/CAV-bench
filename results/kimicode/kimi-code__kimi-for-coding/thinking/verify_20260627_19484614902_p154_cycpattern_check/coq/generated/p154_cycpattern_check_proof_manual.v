Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260627_19484614902_p154_cycpattern_check Require Import p154_cycpattern_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p154_cycpattern_check.
Require Import p154_cycpattern_check_helpers.
Local Open Scope sac.

Ltac solve_pure_core :=
  try solve [lia | reflexivity | tauto |
    eauto using
      rotation_match_progress_init,
      rotation_match_progress_match_step,
      rotation_match_progress_mismatch_step,
      rotation_match_progress_to_at_spec,
      rotation_shift_search_init,
      rotation_shift_search_step_match,
      rotation_shift_search_step_no_match,
      rotation_shift_has_match_intro,
      rotation_shift_has_match_bounds,
      rotation_any_search_init,
      rotation_any_search_step_match,
      rotation_any_search_step_no_match,
      rotation_any_search_step_found,
      rotation_shift_search_step_found,
      rotation_any_match_intro,
      rotation_any_match_elim;
    lia |
    unfold rotation_match_progress, rotation_mismatch, rotation_prefix,
           rotation_shift_search, rotation_any_search,
           rotation_match_at_spec, rotation_shift_has_match, rotation_any_match,
           rot_index in *;
    eauto using
      rotation_match_progress_init,
      rotation_match_progress_match_step,
      rotation_match_progress_mismatch_step,
      rotation_match_progress_to_at_spec,
      rotation_shift_search_init,
      rotation_shift_search_step_match,
      rotation_shift_search_step_no_match,
      rotation_shift_has_match_intro,
      rotation_shift_has_match_bounds,
      rotation_any_search_init,
      rotation_any_search_step_match,
      rotation_any_search_step_no_match,
      rotation_any_search_step_found,
      rotation_shift_search_step_found,
      rotation_any_match_intro,
      rotation_any_match_elim;
    lia].

Ltac solve_pure :=
  try subst;
  try split_pures;
  try dump_pre_spatial;
  solve_pure_core.

Ltac cancel_spatial :=
  repeat progress (
    match goal with
    | |- _ |-- _ ** store_int ?x ?v ** _ =>
        cancel (store_int x v)
    | |- _ |-- store_int ?x ?v ** _ =>
        cancel (store_int x v)
    | |- store_int ?x ?v ** _ |-- _ =>
        cancel (store_int x v)
    | |- _ |-- _ ** CharArray.full ?a ?n ?l ** _ =>
        cancel (CharArray.full a n l)
    | |- _ |-- CharArray.full ?a ?n ?l ** _ =>
        cancel (CharArray.full a n l)
    | |- CharArray.full ?a ?n ?l ** _ |-- _ =>
        cancel (CharArray.full a n l)
    end
  ).

Ltac solve_spatial_subgoal :=
  try subst;
  try cancel_spatial;
  try reflexivity;
  try entailer_pure;
  try solve_pure.

Ltac solve_wit_rest :=
  first [
    split_pure_spatial;
    [ solve_spatial_subgoal | solve_pure ]
  | solve_pure
  | solve_spatial_subgoal
  ].

Lemma proof_of_p154_cycpattern_check_entail_wit_1 : p154_cycpattern_check_entail_wit_1.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_1 : p154_cycpattern_check_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_2 : p154_cycpattern_check_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_3 : p154_cycpattern_check_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_4 : p154_cycpattern_check_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_partial_solve_wit_2_pure : p154_cycpattern_check_partial_solve_wit_2_pure.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_partial_solve_wit_3_pure : p154_cycpattern_check_partial_solve_wit_3_pure.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_partial_solve_wit_4_pure : p154_cycpattern_check_partial_solve_wit_4_pure.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_1 : p154_cycpattern_check_return_wit_1.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_2 : p154_cycpattern_check_return_wit_2.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_3 : p154_cycpattern_check_return_wit_3.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_4 : p154_cycpattern_check_return_wit_4.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_1 : rotation_match_at_entail_wit_1.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_1 : rotation_match_at_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_2 : rotation_match_at_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_3 : rotation_match_at_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_4 : rotation_match_at_entail_wit_2_4.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_5 : rotation_match_at_entail_wit_2_5.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_6 : rotation_match_at_entail_wit_2_6.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_7 : rotation_match_at_entail_wit_2_7.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_8 : rotation_match_at_entail_wit_2_8.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_return_wit_1 : rotation_match_at_return_wit_1.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_return_wit_2 : rotation_match_at_return_wit_2.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_safety_wit_3 : rotation_match_at_safety_wit_3.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_match_at_safety_wit_4 : rotation_match_at_safety_wit_4.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_1 : rotation_occurs_at_shift_entail_wit_1.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_1 : rotation_occurs_at_shift_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_2 : rotation_occurs_at_shift_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_3 : rotation_occurs_at_shift_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_4 : rotation_occurs_at_shift_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_occurs_at_shift_partial_solve_wit_1_pure : rotation_occurs_at_shift_partial_solve_wit_1_pure.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_occurs_at_shift_partial_solve_wit_2_pure : rotation_occurs_at_shift_partial_solve_wit_2_pure.
Proof.
  pre_process.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_occurs_at_shift_return_wit_1 : rotation_occurs_at_shift_return_wit_1.
Proof.
  pre_process.
  Left.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

Lemma proof_of_rotation_occurs_at_shift_return_wit_2 : rotation_occurs_at_shift_return_wit_2.
Proof.
  pre_process.
  Right.
  solve_wit_rest.
  all: try solve_pure.
  Unshelve.
  all: try solve [lia | reflexivity | tauto | exact 0%Z | exact 1%Z].
Qed.

