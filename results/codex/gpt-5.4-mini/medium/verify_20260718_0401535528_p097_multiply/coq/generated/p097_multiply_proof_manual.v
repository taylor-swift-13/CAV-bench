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
From SimpleC.EE.CAV.verify_20260718_0401535528_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.verify_20260718_0401535528_p097_multiply Require Import p097_multiply_proof_auto.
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
  intros x_pre Hge Hmin Hmax.
  rewrite Z.abs_eq by lia.
  reflexivity.
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  intros x_pre Hlt Hmin Hmax.
  rewrite Z.abs_neq by lia.
  reflexivity.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_1 : multiply_safety_wit_1_split_goal_1.
Proof.
  intros b_pre a_pre retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  pre_process.
  dump_pre_spatial.
  subst retval retval_2.
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Z.rem_mod_nonneg by lia.
  assert (Hza : 0 <= Zabs a_pre) by apply Z.abs_nonneg.
  assert (Ha : 0 <= Zabs a_pre mod 10 < 10).
  { exact (Z.mod_pos_bound (Zabs a_pre) 10 ltac:(lia)). }
  assert (Hzb : 0 <= Zabs b_pre) by apply Z.abs_nonneg.
  assert (Hb : 0 <= Zabs b_pre mod 10 < 10).
  { exact (Z.mod_pos_bound (Zabs b_pre) 10 ltac:(lia)). }
  assert (Ha_le : Zabs a_pre mod 10 <= 9) by lia.
  assert (Hb_le : Zabs b_pre mod 10 <= 9) by lia.
  assert (Hbound : (Zabs a_pre mod 10) * (Zabs b_pre mod 10) <= 81).
  { replace 81 with (9 * 9) by reflexivity.
    apply Z.mul_le_mono_nonneg; lia. }
  assert (Hmax : 9 * 9 <= INT_MAX).
  { replace INT_MAX with 2147483647 by reflexivity.
    lia. }
  lia.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_2 : multiply_safety_wit_1_split_goal_2.
Proof.
  intros b_pre a_pre retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  pre_process.
  dump_pre_spatial.
  subst retval retval_2.
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Z.rem_mod_nonneg by lia.
  assert (Hza : 0 <= Zabs a_pre) by apply Z.abs_nonneg.
  assert (Ha : 0 <= Zabs a_pre mod 10 < 10).
  { exact (Z.mod_pos_bound (Zabs a_pre) 10 ltac:(lia)). }
  assert (Hzb : 0 <= Zabs b_pre) by apply Z.abs_nonneg.
  assert (Hb : 0 <= Zabs b_pre mod 10 < 10).
  { exact (Z.mod_pos_bound (Zabs b_pre) 10 ltac:(lia)). }
  assert (Hnonneg : 0 <= (Zabs a_pre mod 10) * (Zabs b_pre mod 10)).
  { apply Z.mul_nonneg_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_multiply_safety_wit_1 : multiply_safety_wit_1.
Proof.
  left.
  intros b_pre a_pre retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  pre_process.
  split_pures.
  - exact (proof_of_multiply_safety_wit_1_split_goal_1
      b_pre a_pre retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
  - exact (proof_of_multiply_safety_wit_1_split_goal_2
      b_pre a_pre retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_multiply_return_wit_1_split_goal_1 : multiply_return_wit_1_split_goal_1.
Proof.
  intros b_pre a_pre retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  subst retval retval_2.
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Z.rem_mod_nonneg by lia.
  unfold problem_97_spec.
  reflexivity.
Qed.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  left.
  intros b_pre a_pre retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    dump_pre_spatial.
    exact (proof_of_multiply_return_wit_1_split_goal_1
      b_pre a_pre retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.
