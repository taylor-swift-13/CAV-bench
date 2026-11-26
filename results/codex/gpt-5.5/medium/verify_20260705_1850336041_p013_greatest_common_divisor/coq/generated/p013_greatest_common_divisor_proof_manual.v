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
From SimpleC.EE.CAV.verify_20260705_1850336041_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260705_1850336041_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p013_greatest_common_divisor.
Local Open Scope sac.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_1 : greatest_common_divisor_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_2 : greatest_common_divisor_entail_wit_2_1_split_goal_2.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  right.
  pre_process.
  entailer!.
  - rewrite Z.gcd_rem by lia.
    exact PreH3.
  - pose proof (Z.rem_bound_pos_pos b a ltac:(lia) ltac:(lia)).
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_1 : greatest_common_divisor_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_2 : greatest_common_divisor_entail_wit_2_2_split_goal_2.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  right.
  pre_process.
  entailer!.
  - rewrite Z.gcd_rem by lia.
    rewrite Z.gcd_comm.
    exact PreH3.
  - pose proof (Z.rem_bound_pos_pos a b ltac:(lia) ltac:(lia)).
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1_split_goal_1 : greatest_common_divisor_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hgcd_ab : Zgcd a b = a).
  {
    pose proof (Z.gcd_rem b a ltac:(lia)) as Hgcd_rem.
    rewrite PreH1 in Hgcd_rem.
    rewrite Z.gcd_0_l_nonneg in Hgcd_rem by lia.
    symmetry.
    exact Hgcd_rem.
  }
  assert (Hgcd_pre : Zgcd a_pre b_pre = a) by congruence.
  split.
  - apply Z.mod_divide; try lia.
    rewrite <- Hgcd_pre.
    apply Z.gcd_divide_l.
  - split.
    + apply Z.mod_divide; try lia.
      rewrite <- Hgcd_pre.
      apply Z.gcd_divide_r.
    + intros x Hxa Hxb Hxpos.
      apply Z.divide_pos_le; try lia.
      rewrite <- Hgcd_pre.
      apply Z.gcd_greatest.
      * apply Z.mod_divide; lia.
      * apply Z.mod_divide; lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2_split_goal_1 : greatest_common_divisor_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hgcd_ab : Zgcd a b = b).
  {
    pose proof (Z.gcd_rem a b ltac:(lia)) as Hgcd_rem.
    rewrite PreH1 in Hgcd_rem.
    rewrite Z.gcd_0_l_nonneg in Hgcd_rem by lia.
    rewrite Z.gcd_comm.
    symmetry.
    exact Hgcd_rem.
  }
  assert (Hgcd_pre : Zgcd a_pre b_pre = b) by congruence.
  split.
  - apply Z.mod_divide; try lia.
    rewrite <- Hgcd_pre.
    apply Z.gcd_divide_l.
  - split.
    + apply Z.mod_divide; try lia.
      rewrite <- Hgcd_pre.
      apply Z.gcd_divide_r.
    + intros x Hxa Hxb Hxpos.
      apply Z.divide_pos_le; try lia.
      rewrite <- Hgcd_pre.
      apply Z.gcd_greatest.
      * apply Z.mod_divide; lia.
      * apply Z.mod_divide; lia.
Qed.
