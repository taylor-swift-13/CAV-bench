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
From SimpleC.EE.CAV.proof_20260706_0154352161_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.proof_20260706_0154352161_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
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
  pose proof (Z.rem_bound_pos b a ltac:(lia) ltac:(lia)).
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
  - pose proof (Z.rem_bound_pos b a ltac:(lia) ltac:(lia)).
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_1 : greatest_common_divisor_entail_wit_2_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  pose proof (Z.rem_bound_pos a b ltac:(lia) ltac:(lia)).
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
  - pose proof (Z.rem_bound_pos a b ltac:(lia) ltac:(lia)).
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1_split_goal_1 : greatest_common_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold coins_13.problem_13_spec.
  assert (Hgcd_ab : Z.gcd a b = a).
  { apply (proj1 (Z.divide_gcd_iff a b ltac:(lia))).
    apply (proj1 (Z.rem_divide b a ltac:(lia))).
    exact PreH1. }
  assert (Hgcd_pre : Z.gcd a_pre b_pre = a) by (rewrite <- PreH3; exact Hgcd_ab).
  split.
  - apply (proj2 (Z.mod_divide a_pre a ltac:(lia))).
    rewrite <- Hgcd_pre.
    apply Z.gcd_divide_l.
  - split.
    + apply (proj2 (Z.mod_divide b_pre a ltac:(lia))).
      rewrite <- Hgcd_pre.
      apply Z.gcd_divide_r.
    + intros x Hxa Hxb Hxpos.
      assert (Hxdiva : (x | a_pre)) by
        (apply (proj1 (Z.mod_divide a_pre x ltac:(lia))); exact Hxa).
      assert (Hxdivb : (x | b_pre)) by
        (apply (proj1 (Z.mod_divide b_pre x ltac:(lia))); exact Hxb).
      pose proof (Z.gcd_greatest a_pre b_pre x Hxdiva Hxdivb) as Hxg.
      rewrite Hgcd_pre in Hxg.
      apply Z.divide_pos_le; lia || exact Hxg.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold coins_13.problem_13_spec.
  assert (Hgcd_ab : Z.gcd a b = a).
  { apply (proj1 (Z.divide_gcd_iff a b ltac:(lia))).
    apply (proj1 (Z.rem_divide b a ltac:(lia))).
    exact PreH1. }
  assert (Hgcd_pre : Z.gcd a_pre b_pre = a) by (rewrite <- PreH3; exact Hgcd_ab).
  split.
  - apply (proj2 (Z.mod_divide a_pre a ltac:(lia))).
    rewrite <- Hgcd_pre.
    apply Z.gcd_divide_l.
  - split.
    + apply (proj2 (Z.mod_divide b_pre a ltac:(lia))).
      rewrite <- Hgcd_pre.
      apply Z.gcd_divide_r.
    + intros x Hxa Hxb Hxpos.
      assert (Hxdiva : (x | a_pre)) by
        (apply (proj1 (Z.mod_divide a_pre x ltac:(lia))); exact Hxa).
      assert (Hxdivb : (x | b_pre)) by
        (apply (proj1 (Z.mod_divide b_pre x ltac:(lia))); exact Hxb).
      pose proof (Z.gcd_greatest a_pre b_pre x Hxdiva Hxdivb) as Hxg.
      rewrite Hgcd_pre in Hxg.
      apply Z.divide_pos_le; lia || exact Hxg.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2_split_goal_1 : greatest_common_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold coins_13.problem_13_spec.
  assert (Hgcd_ab : Z.gcd a b = b).
  { rewrite Z.gcd_comm.
    apply (proj1 (Z.divide_gcd_iff b a ltac:(lia))).
    apply (proj1 (Z.rem_divide a b ltac:(lia))).
    exact PreH1. }
  assert (Hgcd_pre : Z.gcd a_pre b_pre = b) by (rewrite <- PreH3; exact Hgcd_ab).
  split.
  - apply (proj2 (Z.mod_divide a_pre b ltac:(lia))).
    rewrite <- Hgcd_pre.
    apply Z.gcd_divide_l.
  - split.
    + apply (proj2 (Z.mod_divide b_pre b ltac:(lia))).
      rewrite <- Hgcd_pre.
      apply Z.gcd_divide_r.
    + intros x Hxa Hxb Hxpos.
      assert (Hxdiva : (x | a_pre)) by
        (apply (proj1 (Z.mod_divide a_pre x ltac:(lia))); exact Hxa).
      assert (Hxdivb : (x | b_pre)) by
        (apply (proj1 (Z.mod_divide b_pre x ltac:(lia))); exact Hxb).
      pose proof (Z.gcd_greatest a_pre b_pre x Hxdiva Hxdivb) as Hxg.
      rewrite Hgcd_pre in Hxg.
      apply Z.divide_pos_le; lia || exact Hxg.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold coins_13.problem_13_spec.
  assert (Hgcd_ab : Z.gcd a b = b).
  { rewrite Z.gcd_comm.
    apply (proj1 (Z.divide_gcd_iff b a ltac:(lia))).
    apply (proj1 (Z.rem_divide a b ltac:(lia))).
    exact PreH1. }
  assert (Hgcd_pre : Z.gcd a_pre b_pre = b) by (rewrite <- PreH3; exact Hgcd_ab).
  split.
  - apply (proj2 (Z.mod_divide a_pre b ltac:(lia))).
    rewrite <- Hgcd_pre.
    apply Z.gcd_divide_l.
  - split.
    + apply (proj2 (Z.mod_divide b_pre b ltac:(lia))).
      rewrite <- Hgcd_pre.
      apply Z.gcd_divide_r.
    + intros x Hxa Hxb Hxpos.
      assert (Hxdiva : (x | a_pre)) by
        (apply (proj1 (Z.mod_divide a_pre x ltac:(lia))); exact Hxa).
      assert (Hxdivb : (x | b_pre)) by
        (apply (proj1 (Z.mod_divide b_pre x ltac:(lia))); exact Hxb).
      pose proof (Z.gcd_greatest a_pre b_pre x Hxdiva Hxdivb) as Hxg.
      rewrite Hgcd_pre in Hxg.
      apply Z.divide_pos_le; lia || exact Hxg.
Qed.
