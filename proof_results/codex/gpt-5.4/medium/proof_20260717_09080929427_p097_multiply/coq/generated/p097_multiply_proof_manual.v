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
From SimpleC.EE.CAV.proof_20260717_09080929427_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.proof_20260717_09080929427_p097_multiply Require Import p097_multiply_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p097_multiply.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof.
  intros x_pre Hge _ _.
  apply eq_sym.
  apply Z.abs_eq.
  apply Z.ge_le.
  exact Hge.
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  intros x_pre Hlt _ _.
  apply eq_sym.
  apply Z.abs_neq.
  lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_1 : multiply_safety_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  subst retval retval_2.
  pose proof (Z.rem_bound_pos (Z.abs a_pre) 10 (Z.abs_nonneg a_pre) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (Z.abs b_pre) 10 (Z.abs_nonneg b_pre) ltac:(lia)) as Hb.
  assert (Hra: 0 <= Zabs a_pre % 10) by (destruct Ha; lia).
  assert (Hrb: 0 <= Zabs b_pre % 10) by (destruct Hb; lia).
  assert (Hra9: Zabs a_pre % 10 <= 9) by (destruct Ha; lia).
  assert (Hrb9: Zabs b_pre % 10 <= 9) by (destruct Hb; lia).
  assert (Hprod81: (Zabs a_pre % 10) * (Zabs b_pre % 10) <= 81) by nia.
  eapply Z.le_trans.
  exact Hprod81.
  lia.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_2 : multiply_safety_wit_1_split_goal_2.
Proof.
  pre_process.
  entailer!.
  subst retval retval_2.
  pose proof (Z.rem_bound_pos (Z.abs a_pre) 10 (Z.abs_nonneg a_pre) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (Z.abs b_pre) 10 (Z.abs_nonneg b_pre) ltac:(lia)) as Hb.
  assert (Hra: 0 <= Zabs a_pre % 10) by (destruct Ha; lia).
  assert (Hrb: 0 <= Zabs b_pre % 10) by (destruct Hb; lia).
  assert (Hnonneg: 0 <= (Zabs a_pre % 10) * (Zabs b_pre % 10)) by nia.
  eapply Z.le_trans with (m := 0).
  lia.
  exact Hnonneg.
Qed.

Lemma proof_of_multiply_safety_wit_1 : multiply_safety_wit_1.
Proof.
  pre_process.
  split_pures.
  - eapply proof_of_multiply_safety_wit_1_split_goal_1; eauto.
  - eapply proof_of_multiply_safety_wit_1_split_goal_2; eauto.
Qed.

Lemma proof_of_multiply_return_wit_1_split_goal_1 : multiply_return_wit_1_split_goal_1.
Proof.
  intros b_pre a_pre retval retval_2 PreH1 PreH2 _ _ _ _.
  unfold problem_97_spec.
  subst retval retval_2.
  rewrite Z.rem_mod_nonneg by (apply Z.abs_nonneg || lia).
  rewrite Z.rem_mod_nonneg by (apply Z.abs_nonneg || lia).
  reflexivity.
Qed.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  pre_process.
  entailer!.
  eapply proof_of_multiply_return_wit_1_split_goal_1; eauto.
Qed.
