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
From SimpleC.EE.CAV.verify_20260708_09115121942_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260708_09115121942_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p013_greatest_common_divisor.
Local Open Scope sac.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_1 : greatest_common_divisor_entail_wit_2_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  remember (Z.rem b a) as r eqn:Hr.
  assert (Hmod : 0 <= r < a) by (rewrite Hr; apply Z.rem_bound_pos; lia).
  destruct r; simpl in *.
  - exfalso. apply PreH1. reflexivity.
  - lia.
  - lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_2 : greatest_common_divisor_entail_wit_2_1_split_goal_2.
Proof.
  pre_process.
  entailer!.
  rewrite (Z.gcd_rem b a) by lia.
  exact PreH3.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  right.
  intros.
  pre_process.
  entailer!.
  - rewrite (Z.gcd_rem b a) by lia.
    exact PreH3.
  - remember (Z.rem b a) as r eqn:Hr.
    assert (Hmod : 0 <= r < a) by (rewrite Hr; apply Z.rem_bound_pos; lia).
    destruct r; simpl in *.
    + exfalso. apply PreH1. reflexivity.
    + lia.
    + lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_1 : greatest_common_divisor_entail_wit_2_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  remember (Z.rem a b) as r eqn:Hr.
  assert (Hmod : 0 <= r < b) by (rewrite Hr; apply Z.rem_bound_pos; lia).
  destruct r; simpl in *.
  - exfalso. apply PreH1. reflexivity.
  - lia.
  - lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_2 : greatest_common_divisor_entail_wit_2_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  rewrite (Z.gcd_rem a b) by lia.
  rewrite Z.gcd_comm.
  exact PreH3.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  right.
  intros.
  pre_process.
  entailer!.
  - rewrite (Z.gcd_rem a b) by lia.
    rewrite Z.gcd_comm.
    exact PreH3.
  - remember (Z.rem a b) as r eqn:Hr.
    assert (Hmod : 0 <= r < b) by (rewrite Hr; apply Z.rem_bound_pos; lia).
    destruct r; simpl in *.
    + exfalso. apply PreH1. reflexivity.
    + lia.
    + lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1_split_goal_1 : greatest_common_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (Hgcd_ab : Zgcd a b = a).
  { rewrite <- (Z.gcd_rem b a) by lia.
    rewrite PreH1.
    rewrite Z.gcd_0_l.
    rewrite Z.abs_eq; lia. }
  assert (Hgcd : Zgcd a_pre b_pre = a) by (rewrite <- PreH3; exact Hgcd_ab).
  assert (Hgcd_nz : Zgcd a_pre b_pre <> 0).
  { intro Hzero.
    apply Z.gcd_eq_0 in Hzero as [Ha0 Hb0].
    lia. }
  unfold problem_13_spec.
  rewrite <- Hgcd.
  split.
  - pose proof (Z.mod_divide a_pre (Zgcd a_pre b_pre) Hgcd_nz) as Hmod.
    exact (proj2 Hmod (Z.gcd_divide_l a_pre b_pre)).
  - split.
    + pose proof (Z.mod_divide b_pre (Zgcd a_pre b_pre) Hgcd_nz) as Hmod.
      exact (proj2 Hmod (Z.gcd_divide_r a_pre b_pre)).
    + intros x Hxa Hxb Hxpos.
      pose proof (Z.mod_divide a_pre x (ltac:(lia))) as Hmoda.
      pose proof (Z.mod_divide b_pre x (ltac:(lia))) as Hmodb.
      assert (Hxa' : (x | a_pre)%Z) by (apply (proj1 Hmoda); exact Hxa).
      assert (Hxb' : (x | b_pre)%Z) by (apply (proj1 Hmodb); exact Hxb).
      assert (Hxg : (x | Zgcd a_pre b_pre)%Z) by (apply Z.gcd_greatest; assumption).
      eapply Znumtheory.Zdivide_le; eauto; lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  left.
  intros.
  eapply _derivable1_andp_intros.
  - exact (proof_of_greatest_common_divisor_return_wit_1_split_goal_1
             b_pre a_pre a b PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
  - entailer!.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2_split_goal_1 : greatest_common_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (Hgcd_ab : Zgcd a b = b).
  { rewrite Z.gcd_comm.
    rewrite <- (Z.gcd_rem a b) by lia.
    rewrite PreH1.
    rewrite Z.gcd_0_l.
    rewrite Z.abs_eq; lia. }
  assert (Hgcd : Zgcd a_pre b_pre = b) by (rewrite <- PreH3; exact Hgcd_ab).
  assert (Hgcd_nz : Zgcd a_pre b_pre <> 0).
  { intro Hzero.
    apply Z.gcd_eq_0 in Hzero as [Ha0 Hb0].
    lia. }
  unfold problem_13_spec.
  rewrite <- Hgcd.
  split.
  - pose proof (Z.mod_divide a_pre (Zgcd a_pre b_pre) Hgcd_nz) as Hmod.
    exact (proj2 Hmod (Z.gcd_divide_l a_pre b_pre)).
  - split.
    + pose proof (Z.mod_divide b_pre (Zgcd a_pre b_pre) Hgcd_nz) as Hmod.
      exact (proj2 Hmod (Z.gcd_divide_r a_pre b_pre)).
    + intros x Hxa Hxb Hxpos.
      pose proof (Z.mod_divide a_pre x (ltac:(lia))) as Hmoda.
      pose proof (Z.mod_divide b_pre x (ltac:(lia))) as Hmodb.
      assert (Hxa' : (x | a_pre)%Z) by (apply (proj1 Hmoda); exact Hxa).
      assert (Hxb' : (x | b_pre)%Z) by (apply (proj1 Hmodb); exact Hxb).
      assert (Hxg : (x | Zgcd a_pre b_pre)%Z) by (apply Z.gcd_greatest; assumption).
      eapply Znumtheory.Zdivide_le; eauto; lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  left.
  intros.
  eapply _derivable1_andp_intros.
  - exact (proof_of_greatest_common_divisor_return_wit_2_split_goal_1
             b_pre a_pre a b PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
  - entailer!.
Qed.
