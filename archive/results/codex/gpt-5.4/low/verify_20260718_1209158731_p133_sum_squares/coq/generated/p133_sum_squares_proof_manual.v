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
From SimpleC.EE.CAV.verify_20260718_1209158731_p133_sum_squares Require Import p133_sum_squares_goal.
From SimpleC.EE.CAV.verify_20260718_1209158731_p133_sum_squares Require Import p133_sum_squares_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p133_sum_squares.
Local Open Scope sac.

Lemma proof_of_sum_squares_safety_wit_3_split_goal_1 : sum_squares_safety_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_3_split_goal_2 : sum_squares_safety_wit_3_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_3 : sum_squares_safety_wit_3.
Proof.
  left.
  intros.
  split.
  - exact (proof_of_sum_squares_safety_wit_3_split_goal_1
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 m H).
  - exact (proof_of_sum_squares_safety_wit_3_split_goal_2
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 m H).
Qed.

Lemma proof_of_sum_squares_safety_wit_4_split_goal_1 : sum_squares_safety_wit_4_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_4_split_goal_2 : sum_squares_safety_wit_4_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Proof.
  left.
  intros.
  split.
  - exact (proof_of_sum_squares_safety_wit_4_split_goal_1
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 m H).
  - exact (proof_of_sum_squares_safety_wit_4_split_goal_2
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 m H).
Qed.

Lemma proof_of_sum_squares_safety_wit_6_split_goal_1 : sum_squares_safety_wit_6_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_6_split_goal_2 : sum_squares_safety_wit_6_split_goal_2.
Proof.
  intros size_pre denominators_pre numerators_pre dens nums sum i
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H.
  simpl.
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Proof.
  left.
  intros.
  split.
  - exact (proof_of_sum_squares_safety_wit_6_split_goal_1
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
  - exact (proof_of_sum_squares_safety_wit_6_split_goal_2
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
Qed.

Lemma proof_of_sum_squares_safety_wit_8_split_goal_1 : sum_squares_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8_split_goal_2 : sum_squares_safety_wit_8_split_goal_2.
Proof.
  intros size_pre denominators_pre numerators_pre dens nums sum i
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H.
  simpl.
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Proof.
  left.
  intros.
  split.
  - exact (proof_of_sum_squares_safety_wit_8_split_goal_1
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
  - exact (proof_of_sum_squares_safety_wit_8_split_goal_2
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
Qed.

Lemma proof_of_sum_squares_safety_wit_9_split_goal_1 : sum_squares_safety_wit_9_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9_split_goal_2 : sum_squares_safety_wit_9_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Proof.
  left.
  intros.
  split.
  - exact (proof_of_sum_squares_safety_wit_9_split_goal_1
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
  - exact (proof_of_sum_squares_safety_wit_9_split_goal_2
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
Qed.

Lemma proof_of_sum_squares_safety_wit_10_split_goal_1 : sum_squares_safety_wit_10_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10_split_goal_2 : sum_squares_safety_wit_10_split_goal_2.
Proof.
  intros size_pre denominators_pre numerators_pre dens nums sum i
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H.
  simpl.
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10 : sum_squares_safety_wit_10.
Proof.
  left.
  intros.
  split.
  - exact (proof_of_sum_squares_safety_wit_10_split_goal_1
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
  - exact (proof_of_sum_squares_safety_wit_10_split_goal_2
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
Qed.

Lemma proof_of_sum_squares_safety_wit_11_split_goal_1 : sum_squares_safety_wit_11_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11_split_goal_2 : sum_squares_safety_wit_11_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (0 <= i < Zlength nums) by lia.
  specialize (Hpre H).
  nia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11 : sum_squares_safety_wit_11.
Proof.
  left.
  intros.
  split.
  - exact (proof_of_sum_squares_safety_wit_11_split_goal_1
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
  - exact (proof_of_sum_squares_safety_wit_11_split_goal_2
      size_pre denominators_pre numerators_pre dens nums sum i
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 m H).
Qed.

Lemma proof_of_sum_squares_entail_wit_1_split_goal_1 : sum_squares_entail_wit_1_split_goal_1.
Proof.
  intros.
  unfold problem_133_prefix_z in *.
  dump_pre_spatial.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  apply proof_of_sum_squares_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_1_split_goal_1 : sum_squares_entail_wit_2_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_prefix_z in *.
  assert (Hnums : firstn (Z.to_nat (i + 1)) nums = firstn (Z.to_nat i) nums ++ [Znth i nums 0]).
  {
    rewrite (firstn_skipSn 0 (Z.to_nat i) nums) at 1.
    - reflexivity.
    - rewrite Zlength_correct in PreH5. lia.
  }
  assert (Hdens : firstn (Z.to_nat (i + 1)) dens = firstn (Z.to_nat i) dens ++ [Znth i dens 0]).
  {
    rewrite (firstn_skipSn 0 (Z.to_nat i) dens) at 1.
    - reflexivity.
    - rewrite Zlength_correct in PreH6. lia.
  }
  rewrite Hnums, Hdens.
  clear Hnums Hdens.
  revert dens PreH6.
  induction (firstn (Z.to_nat i) nums) as [|a ns IH]; intros dens Hlen.
  - destruct dens as [|d ds]; simpl in *.
    + simpl in PreH10. subst sum. reflexivity.
    + simpl in Hlen. discriminate.
  - destruct dens as [|d ds]; simpl in *.
    + discriminate.
    + inversion Hlen.
      simpl in PreH10.
      rewrite <- IH by assumption.
      simpl.
      exact PreH10.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_1 : sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  apply proof_of_sum_squares_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_2_split_goal_1 : sum_squares_entail_wit_2_2_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_prefix_z in *.
  assert (Hnums : firstn (Z.to_nat (i + 1)) nums = firstn (Z.to_nat i) nums ++ [Znth i nums 0]).
  {
    rewrite (firstn_skipSn 0 (Z.to_nat i) nums) at 1.
    - reflexivity.
    - rewrite Zlength_correct in PreH5. lia.
  }
  assert (Hdens : firstn (Z.to_nat (i + 1)) dens = firstn (Z.to_nat i) dens ++ [Znth i dens 0]).
  {
    rewrite (firstn_skipSn 0 (Z.to_nat i) dens) at 1.
    - reflexivity.
    - rewrite Zlength_correct in PreH6. lia.
  }
  rewrite Hnums, Hdens.
  clear Hnums Hdens.
  revert dens PreH6.
  induction (firstn (Z.to_nat i) nums) as [|a ns IH]; intros dens Hlen.
  - destruct dens as [|d ds]; simpl in *.
    + simpl in PreH10. subst sum. reflexivity.
    + simpl in Hlen. discriminate.
  - destruct dens as [|d ds]; simpl in *.
    + discriminate.
    + inversion Hlen.
      simpl in PreH10.
      rewrite <- IH by assumption.
      simpl.
      exact PreH10.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_2 : sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  apply proof_of_sum_squares_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_sum_squares_return_wit_1_split_goal_1 : sum_squares_return_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_spec_z, problem_133_prefix_z in *.
  assert (Hi : i = size_pre) by lia.
  subst i.
  rewrite firstn_all2 in PreH9.
  - rewrite firstn_all2 in PreH9.
    + exact PreH9.
    + rewrite Zlength_correct in PreH5. lia.
  - rewrite Zlength_correct in PreH4. lia.
Qed.

Lemma proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Proof.
  pre_process.
  entailer!.
  apply proof_of_sum_squares_return_wit_1_split_goal_1.
Qed.
