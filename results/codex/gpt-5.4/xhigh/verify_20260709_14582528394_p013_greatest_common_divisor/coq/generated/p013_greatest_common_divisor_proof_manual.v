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
From SimpleC.EE.CAV.verify_20260709_14582528394_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260709_14582528394_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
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
  pose proof (Z.rem_bound_pos b a ltac:(lia) ltac:(lia)) as Hbound.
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
  - pose proof (Z.rem_bound_pos b a ltac:(lia) ltac:(lia)) as Hbound.
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_1 : greatest_common_divisor_entail_wit_2_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  pose proof (Z.rem_bound_pos a b ltac:(lia) ltac:(lia)) as Hbound.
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
  - pose proof (Z.rem_bound_pos a b ltac:(lia) ltac:(lia)) as Hbound.
    lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1_split_goal_1 : greatest_common_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hg : a = Z.gcd a_pre b_pre).
  {
    pose proof (Z.gcd_rem b a ltac:(lia)) as H.
    rewrite PreH1 in H.
    rewrite Z.gcd_0_l_nonneg in H by lia.
    rewrite PreH3 in H.
    exact H.
  }
  rewrite Hg.
  split.
  - apply Znumtheory.Zdivide_mod.
    apply Z.gcd_divide_l.
  - split.
    + apply Znumtheory.Zdivide_mod.
      apply Z.gcd_divide_r.
    + intros x Hx Hy Hxpos.
      apply Z.divide_pos_le; [lia |].
      apply Z.gcd_greatest.
      * apply Z.mod_divide; lia.
      * apply Z.mod_divide; lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hg : a = Z.gcd a_pre b_pre).
  {
    pose proof (Z.gcd_rem b a ltac:(lia)) as H.
    rewrite PreH1 in H.
    rewrite Z.gcd_0_l_nonneg in H by lia.
    rewrite PreH3 in H.
    exact H.
  }
  rewrite Hg.
  split.
  - apply Znumtheory.Zdivide_mod.
    apply Z.gcd_divide_l.
  - split.
    + apply Znumtheory.Zdivide_mod.
      apply Z.gcd_divide_r.
    + intros x Hx Hy Hxpos.
      apply Z.divide_pos_le; [lia |].
      apply Z.gcd_greatest.
      * apply Z.mod_divide; lia.
      * apply Z.mod_divide; lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2_split_goal_1 : greatest_common_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hg : b = Z.gcd a_pre b_pre).
  {
    pose proof (Z.gcd_rem a b ltac:(lia)) as H.
    rewrite PreH1 in H.
    rewrite Z.gcd_0_l_nonneg in H by lia.
    rewrite Z.gcd_comm in H.
    rewrite PreH3 in H.
    exact H.
  }
  rewrite Hg.
  split.
  - apply Znumtheory.Zdivide_mod.
    apply Z.gcd_divide_l.
  - split.
    + apply Znumtheory.Zdivide_mod.
      apply Z.gcd_divide_r.
    + intros x Hx Hy Hxpos.
      apply Z.divide_pos_le; [lia |].
      apply Z.gcd_greatest.
      * apply Z.mod_divide; lia.
      * apply Z.mod_divide; lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hg : b = Z.gcd a_pre b_pre).
  {
    pose proof (Z.gcd_rem a b ltac:(lia)) as H.
    rewrite PreH1 in H.
    rewrite Z.gcd_0_l_nonneg in H by lia.
    rewrite Z.gcd_comm in H.
    rewrite PreH3 in H.
    exact H.
  }
  rewrite Hg.
  split.
  - apply Znumtheory.Zdivide_mod.
    apply Z.gcd_divide_l.
  - split.
    + apply Znumtheory.Zdivide_mod.
      apply Z.gcd_divide_r.
    + intros x Hx Hy Hxpos.
      apply Z.divide_pos_le; [lia |].
      apply Z.gcd_greatest.
      * apply Z.mod_divide; lia.
      * apply Z.mod_divide; lia.
Qed.
