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
From SimpleC.EE.CAV.proof_20260706_1841493026_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.proof_20260706_1841493026_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import coins_13.
Local Open Scope sac.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_1 : greatest_common_divisor_entail_wit_2_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  pose proof Z.rem_bound_pos b a ltac:(lia) ltac:(lia).
  lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_2 : greatest_common_divisor_entail_wit_2_1_split_goal_2.
Proof.
  pre_process.
  entailer!.
  rewrite Z.gcd_rem by lia.
  exact PreH3.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  right.
  pre_process.
  entailer!.
  - rewrite Z.gcd_rem by lia.
    exact PreH3.
  - pose proof Z.rem_bound_pos b a ltac:(lia) ltac:(lia).
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_1 : greatest_common_divisor_entail_wit_2_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  pose proof Z.rem_bound_pos a b ltac:(lia) ltac:(lia).
  lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_2 : greatest_common_divisor_entail_wit_2_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  rewrite Z.gcd_rem by lia.
  rewrite Z.gcd_comm.
  exact PreH3.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  right.
  pre_process.
  entailer!.
  - rewrite Z.gcd_rem by lia.
    rewrite Z.gcd_comm.
    exact PreH3.
  - pose proof Z.rem_bound_pos a b ltac:(lia) ltac:(lia).
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1_split_goal_1 : greatest_common_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (Hgcd : Z.gcd a b = a).
  {
    rewrite <- (Z.gcd_rem b a) by lia.
    rewrite PreH1.
    rewrite Z.gcd_0_l.
    lia.
  }
  assert (Hgcdpre : Z.gcd a_pre b_pre = a) by (rewrite <- PreH3; exact Hgcd).
  split.
  - replace a with (Z.gcd a_pre b_pre) by exact Hgcdpre.
    apply Z.mod_divide.
    + rewrite Hgcdpre. lia.
    + apply Z.gcd_divide_l.
  - split.
    + replace a with (Z.gcd a_pre b_pre) by exact Hgcdpre.
      apply Z.mod_divide.
      * rewrite Hgcdpre. lia.
      * apply Z.gcd_divide_r.
    + intros x Hmoda Hmodb Hxpos.
      change (a_pre mod x = 0) in Hmoda.
      change (b_pre mod x = 0) in Hmodb.
      apply Z.mod_divide in Hmoda; [| lia].
      apply Z.mod_divide in Hmodb; [| lia].
      rewrite <- Hgcdpre.
      eapply Z.divide_pos_le.
      * rewrite Hgcdpre. lia.
      * exact (Z.gcd_greatest a_pre b_pre x Hmoda Hmodb).
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  assert (Hgcd : Z.gcd a b = a).
  {
    rewrite <- (Z.gcd_rem b a) by lia.
    rewrite PreH1.
    rewrite Z.gcd_0_l.
    lia.
  }
  assert (Hgcdpre : Z.gcd a_pre b_pre = a) by (rewrite <- PreH3; exact Hgcd).
  split.
  - replace a with (Z.gcd a_pre b_pre) by exact Hgcdpre.
    apply Z.mod_divide.
    + rewrite Hgcdpre. lia.
    + apply Z.gcd_divide_l.
  - split.
    + replace a with (Z.gcd a_pre b_pre) by exact Hgcdpre.
      apply Z.mod_divide.
      * rewrite Hgcdpre. lia.
      * apply Z.gcd_divide_r.
    + intros x Hmoda Hmodb Hxpos.
      change (a_pre mod x = 0) in Hmoda.
      change (b_pre mod x = 0) in Hmodb.
      apply Z.mod_divide in Hmoda; [| lia].
      apply Z.mod_divide in Hmodb; [| lia].
      rewrite <- Hgcdpre.
      eapply Z.divide_pos_le.
      * rewrite Hgcdpre. lia.
      * exact (Z.gcd_greatest a_pre b_pre x Hmoda Hmodb).
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2_split_goal_1 : greatest_common_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (Hgcd : Z.gcd a b = b).
  {
    rewrite Z.gcd_comm.
    rewrite <- (Z.gcd_rem a b) by lia.
    rewrite PreH1.
    rewrite Z.gcd_0_l.
    lia.
  }
  assert (Hgcdpre : Z.gcd a_pre b_pre = b) by (rewrite <- PreH3; exact Hgcd).
  split.
  - replace b with (Z.gcd a_pre b_pre) by exact Hgcdpre.
    apply Z.mod_divide.
    + rewrite Hgcdpre. lia.
    + apply Z.gcd_divide_l.
  - split.
    + replace b with (Z.gcd a_pre b_pre) by exact Hgcdpre.
      apply Z.mod_divide.
      * rewrite Hgcdpre. lia.
      * apply Z.gcd_divide_r.
    + intros x Hmoda Hmodb Hxpos.
      change (a_pre mod x = 0) in Hmoda.
      change (b_pre mod x = 0) in Hmodb.
      apply Z.mod_divide in Hmoda; [| lia].
      apply Z.mod_divide in Hmodb; [| lia].
      rewrite <- Hgcdpre.
      eapply Z.divide_pos_le.
      * rewrite Hgcdpre. lia.
      * exact (Z.gcd_greatest a_pre b_pre x Hmoda Hmodb).
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  assert (Hgcd : Z.gcd a b = b).
  {
    rewrite Z.gcd_comm.
    rewrite <- (Z.gcd_rem a b) by lia.
    rewrite PreH1.
    rewrite Z.gcd_0_l.
    lia.
  }
  assert (Hgcdpre : Z.gcd a_pre b_pre = b) by (rewrite <- PreH3; exact Hgcd).
  split.
  - replace b with (Z.gcd a_pre b_pre) by exact Hgcdpre.
    apply Z.mod_divide.
    + rewrite Hgcdpre. lia.
    + apply Z.gcd_divide_l.
  - split.
    + replace b with (Z.gcd a_pre b_pre) by exact Hgcdpre.
      apply Z.mod_divide.
      * rewrite Hgcdpre. lia.
      * apply Z.gcd_divide_r.
    + intros x Hmoda Hmodb Hxpos.
      change (a_pre mod x = 0) in Hmoda.
      change (b_pre mod x = 0) in Hmodb.
      apply Z.mod_divide in Hmoda; [| lia].
      apply Z.mod_divide in Hmodb; [| lia].
      rewrite <- Hgcdpre.
      eapply Z.divide_pos_le.
      * rewrite Hgcdpre. lia.
      * exact (Z.gcd_greatest a_pre b_pre x Hmoda Hmodb).
Qed.
