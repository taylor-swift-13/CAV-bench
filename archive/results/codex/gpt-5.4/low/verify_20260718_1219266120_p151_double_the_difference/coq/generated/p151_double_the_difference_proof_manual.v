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
From SumLib Require Import ZRange.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260718_1219266120_p151_double_the_difference Require Import p151_double_the_difference_goal.
From SimpleC.EE.CAV.verify_20260718_1219266120_p151_double_the_difference Require Import p151_double_the_difference_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p151_double_the_difference.
Local Open Scope sac.

Lemma proof_of_double_the_difference_safety_wit_7_split_goal_1 : double_the_difference_safety_wit_7_split_goal_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  unfold problem_151_pre_z in PreH6.
  unfold problem_151_prefix_z in PreH7.
  destruct PreH6 as [Hall Hbounds].
  assert (Hxrange : -46340 <= x <= 46340).
  {
    apply Forall_forall with (x := x) in Hall.
    2:{
      rewrite PreH5.
      apply Znth_In_Zlength.
      lia.
    }
    exact Hall.
  }
  assert (Hsumrange : 0 <= sum <= INT_MAX).
  {
    rewrite PreH7.
    specialize (Hbounds i).
    assert (0 <= i <= Z.of_nat (length input)) by (rewrite <- Zlength_correct, Hlen; lia).
    specialize (Hbounds H).
    exact Hbounds.
  }
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_7_split_goal_2 : double_the_difference_safety_wit_7_split_goal_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  unfold problem_151_pre_z in PreH6.
  unfold problem_151_prefix_z in PreH7.
  destruct PreH6 as [_ Hbounds].
  assert (Hsumrange : 0 <= sum <= INT_MAX).
  {
    rewrite PreH7.
    specialize (Hbounds i).
    assert (0 <= i <= Z.of_nat (length input)) by (rewrite <- Zlength_correct, Hlen; lia).
    specialize (Hbounds H).
    exact Hbounds.
  }
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_7 : double_the_difference_safety_wit_7.
Proof.
  pre_process.
  - exact proof_of_double_the_difference_safety_wit_7_split_goal_1 _ _ _ _ _ _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  - exact proof_of_double_the_difference_safety_wit_7_split_goal_2 _ _ _ _ _ _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8_split_goal_1 : double_the_difference_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  unfold problem_151_pre_z in PreH6.
  destruct PreH6 as [Hall _].
  assert (Hxrange : -46340 <= x <= 46340).
  {
    apply Forall_forall with (x := x) in Hall.
    2:{
      rewrite PreH5.
      apply Znth_In_Zlength.
      lia.
    }
    exact Hall.
  }
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8_split_goal_2 : double_the_difference_safety_wit_8_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8 : double_the_difference_safety_wit_8.
Proof.
  pre_process.
  - exact proof_of_double_the_difference_safety_wit_8_split_goal_1 _ _ _ _ _ _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  - exact proof_of_double_the_difference_safety_wit_8_split_goal_2 _ _ _ _ _ _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1_split_goal_1 : double_the_difference_entail_wit_1_split_goal_1.
Proof.
  unfold problem_151_prefix_z.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1 : double_the_difference_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_split_goal_1 : double_the_difference_entail_wit_2_split_goal_1.
Proof.
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2 : double_the_difference_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_1_split_goal_1 : double_the_difference_entail_wit_3_1_split_goal_1.
Proof.
  unfold problem_151_prefix_z in *.
  rewrite PreH7.
  assert (Hi : i < Zlength input).
  {
    destruct PreH6 as [Hall _].
    destruct (Z_lt_ge_dec i (Zlength input)) as [Hlt | Hge]; auto.
    assert (Hx0 : x = 0).
    {
      rewrite PreH5.
      unfold Znth.
      rewrite nth_overflow in Hge.
      2:{ rewrite Zlength_correct. lia. }
      lia.
    }
    lia.
  }
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite firstn_S by (rewrite Zlength_correct; lia).
  rewrite PreH5, PreH1.
  simpl.
  nia.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_1 : double_the_difference_entail_wit_3_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_2_split_goal_1 : double_the_difference_entail_wit_3_2_split_goal_1.
Proof.
  unfold problem_151_prefix_z in *.
  rewrite PreH6.
  destruct (Z_lt_ge_dec i (Zlength input)) as [Hi | Hi].
  - replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite firstn_S by (rewrite Zlength_correct; lia).
    rewrite PreH4.
    simpl.
    nia.
  - rewrite firstn_all2 by (rewrite Zlength_correct in Hi; lia).
    rewrite firstn_all2 by (rewrite Zlength_correct in Hi; lia).
    reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_2 : double_the_difference_entail_wit_3_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_3_split_goal_1 : double_the_difference_entail_wit_3_3_split_goal_1.
Proof.
  unfold problem_151_prefix_z in *.
  rewrite PreH7.
  assert (Hi : i < Zlength input).
  {
    destruct PreH6 as [Hall _].
    destruct (Z_lt_ge_dec i (Zlength input)) as [Hlt | Hge]; auto.
    assert (Hx0 : x = 0).
    {
      rewrite PreH5.
      unfold Znth.
      rewrite nth_overflow in Hge.
      2:{ rewrite Zlength_correct. lia. }
      lia.
    }
    lia.
  }
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite firstn_S by (rewrite Zlength_correct; lia).
  rewrite PreH5.
  simpl.
  unfold contribution_151_z.
  rewrite Z.ltb_lt by lia.
  destruct (Z.odd x); [nia | exfalso; apply PreH1; now rewrite Zmod_odd in Heqb].
Qed.

Lemma proof_of_double_the_difference_entail_wit_3_3 : double_the_difference_entail_wit_3_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_double_the_difference_return_wit_1_split_goal_1 : double_the_difference_return_wit_1_split_goal_1.
Proof.
  unfold problem_151_spec_z, problem_151_prefix_z in *.
  rewrite PreH5.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  rewrite <- Hlen.
  rewrite firstn_all2 by lia.
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_return_wit_1 : double_the_difference_return_wit_1.
Proof.
  pre_process.
Qed.
