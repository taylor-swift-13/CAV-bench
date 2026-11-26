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
From SimpleC.EE.CAV.verify_20260720_04275312904_p160_do_algebra Require Import p160_do_algebra_goal.
From SimpleC.EE.CAV.verify_20260720_04275312904_p160_do_algebra Require Import p160_do_algebra_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p160_do_algebra.
Local Open Scope sac.

Lemma proof_of_operator_code_return_wit_1_split_goal_1 : operator_code_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_operator_code_return_wit_1 : operator_code_return_wit_1.
Proof.
  pre_process_default. split_pure_spatial.
  - first [cancel (store_string op_pre payload) | cancel].
  - dump_pre_spatial. unfold operator_code_payload_160, c_string in *.
    match goal with H : operator_payload_valid_160 _ |- _ =>
      unfold operator_payload_valid_160 in H; destruct H as [_ [_ Hdisj]] end.
    destruct Hdisj as [H | [H | [H | [H | H]]]]; subst payload; cbn in *; simpl in *;
      try lia; try congruence; try discriminate; try reflexivity.
Qed.



Lemma proof_of_operator_code_return_wit_2_split_goal_1 : operator_code_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_operator_code_return_wit_2 : operator_code_return_wit_2.
Proof.
  pre_process_default. split_pure_spatial.
  - first [cancel (store_string op_pre payload) | cancel].
  - dump_pre_spatial. unfold operator_code_payload_160, c_string in *.
    match goal with H : operator_payload_valid_160 _ |- _ =>
      unfold operator_payload_valid_160 in H; destruct H as [_ [_ Hdisj]] end.
    destruct Hdisj as [H | [H | [H | [H | H]]]]; subst payload; cbn in *; simpl in *;
      try lia; try congruence; try discriminate; try reflexivity.
Qed.



Lemma proof_of_operator_code_return_wit_3_split_goal_1 : operator_code_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_operator_code_return_wit_3 : operator_code_return_wit_3.
Proof.
  pre_process_default. split_pure_spatial.
  - first [cancel (store_string op_pre payload) | cancel].
  - dump_pre_spatial. unfold operator_code_payload_160, c_string in *.
    match goal with H : operator_payload_valid_160 _ |- _ =>
      unfold operator_payload_valid_160 in H; destruct H as [_ [_ Hdisj]] end.
    destruct Hdisj as [H | [H | [H | [H | H]]]]; subst payload; cbn in *; simpl in *;
      try lia; try congruence; try discriminate; try reflexivity.
Qed.



Lemma proof_of_operator_code_return_wit_4_split_goal_1 : operator_code_return_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_operator_code_return_wit_4 : operator_code_return_wit_4.
Proof.
  pre_process_default. split_pure_spatial.
  - first [cancel (store_string op_pre payload) | cancel].
  - dump_pre_spatial. unfold operator_code_payload_160, c_string in *.
    match goal with H : operator_payload_valid_160 _ |- _ =>
      unfold operator_payload_valid_160 in H; destruct H as [_ [_ Hdisj]] end.
    destruct Hdisj as [H | [H | [H | [H | H]]]]; subst payload; cbn in *; simpl in *;
      try lia; try congruence; try discriminate; try reflexivity.
Qed.



Lemma proof_of_operator_code_return_wit_5_split_goal_1 : operator_code_return_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_operator_code_return_wit_5 : operator_code_return_wit_5.
Proof.
  pre_process_default. split_pure_spatial.
  - first [cancel (store_string op_pre payload) | cancel].
  - dump_pre_spatial. unfold operator_code_payload_160, c_string in *.
    match goal with H : operator_payload_valid_160 _ |- _ =>
      unfold operator_payload_valid_160 in H; destruct H as [_ [_ Hdisj]] end.
    destruct Hdisj as [H | [H | [H | [H | H]]]]; subst payload; cbn in *; simpl in *;
      try lia; try congruence; try discriminate; try reflexivity.
Qed.



Lemma proof_of_int_pow_safety_wit_3_split_goal_1 : int_pow_safety_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_int_pow_safety_wit_3_split_goal_2 : int_pow_safety_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_int_pow_safety_wit_3 : int_pow_safety_wit_3.
Proof.
  pre_process_default.
  assert (Hrb : INT_MIN <= result * base <= INT_MAX).
  { rewrite PreH4. unfold Zpow_160. rewrite (Z.mul_comm (Z.pow base i) base).
    rewrite <- Z.pow_succ_r by lia. replace (Z.succ i) with (i + 1) by lia.
    unfold pow_prefix_safe_160, int_range_160, Zpow_160 in PreH5.
    destruct PreH5 as [Hexp Hk]. assert (Hr : 0 <= i + 1 <= exp0) by lia.
    specialize (Hk (i + 1) Hr). lia. }
  pre_process_default.
Qed.



Lemma proof_of_int_pow_entail_wit_1_split_goal_1 : int_pow_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_int_pow_entail_wit_1 : int_pow_entail_wit_1.
Proof. pre_process_default. Qed.



Lemma proof_of_int_pow_entail_wit_2_split_goal_1 : int_pow_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_int_pow_entail_wit_2 : int_pow_entail_wit_2.
Proof.
  pre_process_default.
  assert (HP3 : result * base = Zpow_160 base (i + 1))
    by (rewrite PreH4; unfold Zpow_160; rewrite (Z.mul_comm (Z.pow base i) base);
        rewrite <- Z.pow_succ_r by lia; replace (Z.succ i) with (i + 1) by lia; reflexivity).
  pre_process_default.
Qed.



Lemma proof_of_int_pow_return_wit_1_split_goal_1 : int_pow_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_int_pow_return_wit_1 : int_pow_return_wit_1.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_13_split_goal_1 : eval_range_safety_wit_13_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_13_split_goal_2 : eval_range_safety_wit_13_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_13 : eval_range_safety_wit_13.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_14_split_goal_1 : eval_range_safety_wit_14_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_14_split_goal_2 : eval_range_safety_wit_14_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_14 : eval_range_safety_wit_14.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_27_split_goal_1 : eval_range_safety_wit_27_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_27_split_goal_2 : eval_range_safety_wit_27_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_27 : eval_range_safety_wit_27.
Proof. Admitted. 

Lemma proof_of_eval_range_safety_wit_28_split_goal_1 : eval_range_safety_wit_28_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_28_split_goal_2 : eval_range_safety_wit_28_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_safety_wit_28 : eval_range_safety_wit_28.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_1_split_goal_1 : eval_range_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_1 : eval_range_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_1_split_goal_1 : eval_range_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_2_1 : eval_range_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_2_split_goal_1 : eval_range_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_2_2 : eval_range_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_2_3_split_goal_1 : eval_range_entail_wit_2_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_2_3 : eval_range_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_3_split_goal_1 : eval_range_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_3 : eval_range_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_4_1_split_goal_1 : eval_range_entail_wit_4_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_4_1 : eval_range_entail_wit_4_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_4_2_split_goal_1 : eval_range_entail_wit_4_2_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_4_2 : eval_range_entail_wit_4_2.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_4_3_split_goal_1 : eval_range_entail_wit_4_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_4_3 : eval_range_entail_wit_4_3.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_5_split_goal_1 : eval_range_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_5 : eval_range_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_6_1_split_goal_1 : eval_range_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_6_1 : eval_range_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_6_2_split_goal_1 : eval_range_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_6_2 : eval_range_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_eval_range_entail_wit_6_3_split_goal_1 : eval_range_entail_wit_6_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_entail_wit_6_3 : eval_range_entail_wit_6_3.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_1_split_goal_1 : eval_range_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_1_split_goal_spatial : eval_range_return_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_1 : eval_range_return_wit_1.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_2_split_goal_1 : eval_range_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_2_split_goal_spatial : eval_range_return_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_2 : eval_range_return_wit_2.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_3_split_goal_1 : eval_range_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_3_split_goal_spatial : eval_range_return_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_3 : eval_range_return_wit_3.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_4_split_goal_1 : eval_range_return_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_4_split_goal_spatial : eval_range_return_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_4 : eval_range_return_wit_4.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_5_split_goal_1 : eval_range_return_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_5_split_goal_spatial : eval_range_return_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_5 : eval_range_return_wit_5.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_6_split_goal_1 : eval_range_return_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_6_split_goal_spatial : eval_range_return_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_6 : eval_range_return_wit_6.
Proof. Admitted. 

Lemma proof_of_eval_range_return_wit_7_split_goal_1 : eval_range_return_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_return_wit_7 : eval_range_return_wit_7.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_4_pure_split_goal_1 : eval_range_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_4_pure : eval_range_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_5_pure_split_goal_1 : eval_range_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_5_pure : eval_range_partial_solve_wit_5_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_9_pure_split_goal_1 : eval_range_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_9_pure : eval_range_partial_solve_wit_9_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_10_pure_split_goal_1 : eval_range_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_10_pure : eval_range_partial_solve_wit_10_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_13_pure_split_goal_1 : eval_range_partial_solve_wit_13_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_13_pure : eval_range_partial_solve_wit_13_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_14_pure_split_goal_1 : eval_range_partial_solve_wit_14_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_14_pure : eval_range_partial_solve_wit_14_pure.
Proof. Admitted. 

Lemma proof_of_eval_range_partial_solve_wit_15_pure_split_goal_1 : eval_range_partial_solve_wit_15_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_15_pure_split_goal_2 : eval_range_partial_solve_wit_15_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_15_pure_split_goal_3 : eval_range_partial_solve_wit_15_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_eval_range_partial_solve_wit_15_pure : eval_range_partial_solve_wit_15_pure.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_1_split_goal_1 : do_algebra_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_1 : do_algebra_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_2_split_goal_1 : do_algebra_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2_split_goal_2 : do_algebra_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2_split_goal_3 : do_algebra_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2_split_goal_4 : do_algebra_entail_wit_2_split_goal_4.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_2 : do_algebra_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_3_split_goal_1 : do_algebra_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_3 : do_algebra_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_4_split_goal_spatial : do_algebra_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_4 : do_algebra_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_do_algebra_entail_wit_5_split_goal_1 : do_algebra_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_5_split_goal_2 : do_algebra_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_5_split_goal_3 : do_algebra_entail_wit_5_split_goal_3.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_5_split_goal_spatial : do_algebra_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_do_algebra_entail_wit_5 : do_algebra_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_do_algebra_return_wit_1_split_goal_1 : do_algebra_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_return_wit_1 : do_algebra_return_wit_1.
Proof. Admitted. 

Lemma proof_of_do_algebra_partial_solve_wit_2_pure_split_goal_1 : do_algebra_partial_solve_wit_2_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_do_algebra_partial_solve_wit_2_pure : do_algebra_partial_solve_wit_2_pure.
Proof. Admitted. 

