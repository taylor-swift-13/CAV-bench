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
From SimpleC.EE.CAV.verify_20260716_14112421668_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.verify_20260716_14112421668_p097_multiply Require Import p097_multiply_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p097_multiply.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  left.
  pre_process; try entailer!.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  left.
  pre_process; try entailer!.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_1 : multiply_safety_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_multiply_safety_wit_1_split_goal_2 : multiply_safety_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_multiply_safety_wit_1 : multiply_safety_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  - subst retval retval_2.
    assert (H1: 0 <= Z.abs a_pre % 10 < 10) by (apply Z.rem_bound_pos_pos; lia).
    assert (H2: 0 <= Z.abs b_pre % 10 < 10) by (apply Z.rem_bound_pos_pos; lia).
    assert (H3l: 0 <= (Z.abs a_pre % 10) * (Z.abs b_pre % 10)) by (apply Z.mul_nonneg_nonneg; lia).
    assert (H3r: (Z.abs a_pre % 10) * (Z.abs b_pre % 10) <= 81).
    { assert (Z.abs a_pre % 10 * (Z.abs b_pre % 10) <= 9 * (Z.abs b_pre % 10)) by (apply Z.mul_le_mono_nonneg_r; lia).
      assert (9 * (Z.abs b_pre % 10) <= 9 * 9) by (apply Z.mul_le_mono_nonneg_l; lia).
      lia. }
    apply (Z.le_trans _ 0 _); [vm_compute; intros H; inversion H | exact H3l].
  - subst retval retval_2.
    assert (H1: 0 <= Z.abs a_pre % 10 < 10) by (apply Z.rem_bound_pos_pos; lia).
    assert (H2: 0 <= Z.abs b_pre % 10 < 10) by (apply Z.rem_bound_pos_pos; lia).
    assert (H3l: 0 <= (Z.abs a_pre % 10) * (Z.abs b_pre % 10)) by (apply Z.mul_nonneg_nonneg; lia).
    assert (H3r: (Z.abs a_pre % 10) * (Z.abs b_pre % 10) <= 81).
    { assert (Z.abs a_pre % 10 * (Z.abs b_pre % 10) <= 9 * (Z.abs b_pre % 10)) by (apply Z.mul_le_mono_nonneg_r; lia).
      assert (9 * (Z.abs b_pre % 10) <= 9 * 9) by (apply Z.mul_le_mono_nonneg_l; lia).
      lia. }
    apply (Z.le_trans _ 81 _); [exact H3r | vm_compute; intros H; inversion H].
Qed.

Lemma proof_of_multiply_return_wit_1_split_goal_1 : multiply_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  left.
  pre_process; try entailer!.
  unfold problem_97_spec.
  subst retval retval_2.
  rewrite (Z.rem_mod_nonneg (Z.abs a_pre) 10); [| apply Z.abs_nonneg | lia].
  rewrite (Z.rem_mod_nonneg (Z.abs b_pre) 10); [| apply Z.abs_nonneg | lia].
  reflexivity.
Qed.
