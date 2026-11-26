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
From SimpleC.EE.CAV.proof_20260717_09212310442_p151_double_the_difference Require Import p151_double_the_difference_goal.
From SimpleC.EE.CAV.proof_20260717_09212310442_p151_double_the_difference Require Import p151_double_the_difference_proof_auto.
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
  destruct PreH10 as [_ Hprefix_bound].
  pose proof (Hprefix_bound (i + 1)) as Hnext.
  assert (0 <= i + 1 <= Z.of_nat (length input)).
  {
    rewrite <- Zlength_correct.
    rewrite PreH9.
    lia.
  }
  specialize (Hnext H).
  unfold problem_151_prefix_z in PreH11.
  assert (Hsum_app_single :
            forall l y,
              sum_contributions_151 (l ++ y :: nil) =
              sum_contributions_151 l + contribution_151_z y).
  {
    intros l y.
    induction l as [| a l IH]; simpl; lia.
  }
  assert (Hi_nat : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnth : nth_error input (Z.to_nat i) = Some (nth (Z.to_nat i) input 0%Z)).
  {
    apply nth_error_nth'.
    exact Hi_nat.
  }
  destruct (@nth_error_split Z input (Z.to_nat i) (nth (Z.to_nat i) input 0%Z) Hnth)
    as [l1 [l2 [Hinput Hlen]]].
  assert (Hti : Z.to_nat i = length l1) by lia.
  rewrite Hinput in PreH11, Hnext.
  rewrite Hti in PreH11.
  replace (length l1) with (length l1 + 0)%nat in PreH11 by lia.
  rewrite firstn_app_2 in PreH11.
  simpl in PreH11.
  rewrite app_nil_r in PreH11.
  rewrite Z2Nat.inj_add in Hnext by lia.
  rewrite Hti in Hnext.
  replace (length l1 + 1)%nat with (length l1 + 1)%nat in Hnext by lia.
  rewrite firstn_app_2 in Hnext.
  simpl in Hnext.
  rewrite Hsum_app_single in Hnext.
  unfold contribution_151_z in Hnext.
  assert (Hodd : Z.odd (Znth i input 0) = true).
  {
    remember (Znth i input 0) as x eqn:Hx.
    destruct (Z.odd x) eqn:Hzodd; auto.
    assert (Hxmod : x mod 2 <> 0).
    {
      subst x.
      exact PreH1.
    }
    rewrite Zmod_odd, Hzodd in Hxmod.
    discriminate.
  }
  assert (Hpos : (0 <? Znth i input 0) = true).
  {
    apply Z.ltb_lt.
    lia.
  }
  rewrite Hodd, Hpos in Hnext.
  rewrite PreH11 in Hnext.
  lia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_7_split_goal_2 : double_the_difference_safety_wit_7_split_goal_2.
Proof.
  pre_process.
  nia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_7 : double_the_difference_safety_wit_7.
Proof.
  left.
  intros.
  split.
  - apply proof_of_double_the_difference_safety_wit_7_split_goal_1; auto.
  - apply proof_of_double_the_difference_safety_wit_7_split_goal_2; auto.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8_split_goal_1 : double_the_difference_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  destruct PreH10 as [Hall _].
  assert (Hi_nat : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hin : In (Znth i input 0) input).
  {
    unfold Znth.
    apply nth_In.
    lia.
  }
  apply Forall_forall with (x := Znth i input 0) in Hall; [| exact Hin].
  nia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8_split_goal_2 : double_the_difference_safety_wit_8_split_goal_2.
Proof.
  pre_process.
  nia.
Qed.

Lemma proof_of_double_the_difference_safety_wit_8 : double_the_difference_safety_wit_8.
Proof.
  left.
  intros.
  split.
  - apply proof_of_double_the_difference_safety_wit_8_split_goal_1; auto.
  - apply proof_of_double_the_difference_safety_wit_8_split_goal_2; auto.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1_split_goal_1 : double_the_difference_entail_wit_1_split_goal_1.
Proof.
  intros.
  unfold problem_151_prefix_z.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_1 : double_the_difference_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    apply proof_of_double_the_difference_entail_wit_1_split_goal_1; auto.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_1_split_goal_1 : double_the_difference_entail_wit_2_1_split_goal_1.
Proof.
  intros.
  unfold problem_151_prefix_z in PreH11 |- *.
  assert (Hsum_app_single :
            forall l y,
              sum_contributions_151 (l ++ y :: nil) =
              sum_contributions_151 l + contribution_151_z y).
  {
    intros l y.
    induction l as [| a l IH]; simpl; lia.
  }
  assert (Hi_nat : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnth : nth_error input (Z.to_nat i) = Some (nth (Z.to_nat i) input 0%Z)).
  {
    apply nth_error_nth'.
    exact Hi_nat.
  }
  destruct (@nth_error_split Z input (Z.to_nat i) (nth (Z.to_nat i) input 0%Z) Hnth)
    as [l1 [l2 [Hinput Hlen]]].
  assert (Hti : Z.to_nat i = length l1) by lia.
  rewrite Hinput in PreH11 |- *.
  rewrite Hti in PreH11.
  replace (length l1) with (length l1 + 0)%nat in PreH11 by lia.
  rewrite firstn_app_2 in PreH11.
  simpl in PreH11.
  rewrite app_nil_r in PreH11.
  rewrite Z2Nat.inj_add by lia.
  rewrite Hti.
  replace (length l1 + 1)%nat with (length l1 + 1)%nat by lia.
  rewrite firstn_app_2.
  simpl.
  rewrite Hsum_app_single.
  unfold contribution_151_z.
  assert (Hodd : Z.odd (Znth i input 0) = true).
  {
    remember (Znth i input 0) as x eqn:Hx.
    destruct (Z.odd x) eqn:Hzodd; auto.
    assert (Hxmod : x mod 2 <> 0).
    {
      subst x.
      exact PreH1.
    }
    rewrite Zmod_odd, Hzodd in Hxmod.
    discriminate.
  }
  assert (Hpos : (0 <? Znth i input 0) = true).
  {
    apply Z.ltb_lt.
    lia.
  }
  rewrite Hodd, Hpos.
  rewrite PreH11.
  reflexivity.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_1_split_goal_2 : double_the_difference_entail_wit_2_1_split_goal_2.
Proof.
  apply proof_of_double_the_difference_safety_wit_7_split_goal_1.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_1 : double_the_difference_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    + apply proof_of_double_the_difference_entail_wit_2_1_split_goal_1; auto.
    + apply proof_of_double_the_difference_entail_wit_2_1_split_goal_2; auto.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_2_split_goal_1 : double_the_difference_entail_wit_2_2_split_goal_1.
Proof.
  intros.
  unfold problem_151_prefix_z in PreH10 |- *.
  assert (Hsum_app_single :
            forall l y,
              sum_contributions_151 (l ++ y :: nil) =
              sum_contributions_151 l + contribution_151_z y).
  {
    intros l y.
    induction l as [| a l IH]; simpl; lia.
  }
  assert (Hi_nat : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnth : nth_error input (Z.to_nat i) = Some (nth (Z.to_nat i) input 0%Z)).
  {
    apply nth_error_nth'.
    exact Hi_nat.
  }
  destruct (@nth_error_split Z input (Z.to_nat i) (nth (Z.to_nat i) input 0%Z) Hnth)
    as [l1 [l2 [Hinput Hlen]]].
  assert (Hti : Z.to_nat i = length l1) by lia.
  rewrite Hinput in PreH10 |- *.
  rewrite Hti in PreH10.
  replace (length l1) with (length l1 + 0)%nat in PreH10 by lia.
  rewrite firstn_app_2 in PreH10.
  simpl in PreH10.
  rewrite app_nil_r in PreH10.
  rewrite Z2Nat.inj_add by lia.
  rewrite Hti.
  replace (length l1 + 1)%nat with (length l1 + 1)%nat by lia.
  rewrite firstn_app_2.
  simpl.
  rewrite Hsum_app_single.
  unfold contribution_151_z.
  destruct (0 <? Znth i input 0) eqn:Hpos.
  - apply Z.ltb_lt in Hpos.
    lia.
  - rewrite Z.add_0_r.
    exact PreH10.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_2 : double_the_difference_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    apply proof_of_double_the_difference_entail_wit_2_2_split_goal_1; auto.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_3_split_goal_1 : double_the_difference_entail_wit_2_3_split_goal_1.
Proof.
  intros.
  unfold problem_151_prefix_z in PreH11 |- *.
  assert (Hsum_app_single :
            forall l y,
              sum_contributions_151 (l ++ y :: nil) =
              sum_contributions_151 l + contribution_151_z y).
  {
    intros l y.
    induction l as [| a l IH]; simpl; lia.
  }
  assert (Hi_nat : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnth : nth_error input (Z.to_nat i) = Some (nth (Z.to_nat i) input 0%Z)).
  {
    apply nth_error_nth'.
    exact Hi_nat.
  }
  destruct (@nth_error_split Z input (Z.to_nat i) (nth (Z.to_nat i) input 0%Z) Hnth)
    as [l1 [l2 [Hinput Hlen]]].
  assert (Hti : Z.to_nat i = length l1) by lia.
  rewrite Hinput in PreH11 |- *.
  rewrite Hti in PreH11.
  replace (length l1) with (length l1 + 0)%nat in PreH11 by lia.
  rewrite firstn_app_2 in PreH11.
  simpl in PreH11.
  rewrite app_nil_r in PreH11.
  rewrite Z2Nat.inj_add by lia.
  rewrite Hti.
  replace (length l1 + 1)%nat with (length l1 + 1)%nat by lia.
  rewrite firstn_app_2.
  simpl.
  rewrite Hsum_app_single.
  unfold contribution_151_z.
  assert (Hpos : (0 <? Znth i input 0) = true).
  {
    apply Z.ltb_lt.
    lia.
  }
  rewrite Hpos.
  remember (Znth i input 0) as x eqn:Hx.
  destruct (Z.odd x) eqn:Hzodd.
  - assert (Hxmod : x mod 2 = 0).
    {
      subst x.
      exact PreH1.
    }
    rewrite Zmod_odd, Hzodd in Hxmod.
    discriminate.
  - rewrite Z.add_0_r.
    exact PreH11.
Qed.

Lemma proof_of_double_the_difference_entail_wit_2_3 : double_the_difference_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    apply proof_of_double_the_difference_entail_wit_2_3_split_goal_1; auto.
Qed.

Lemma proof_of_double_the_difference_return_wit_1_split_goal_1 : double_the_difference_return_wit_1_split_goal_1.
Proof.
  intros.
  unfold problem_151_spec_z, problem_151_prefix_z in *.
  assert (Hi : i = lst_size_pre) by lia.
  rewrite PreH7 in Hi.
  rewrite Hi in PreH9.
  rewrite <- Zlength_correct in PreH9.
  rewrite Z2Nat.id in PreH9 by lia.
  rewrite firstn_all in PreH9.
  exact PreH9.
Qed.

Lemma proof_of_double_the_difference_return_wit_1 : double_the_difference_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input).
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    apply proof_of_double_the_difference_return_wit_1_split_goal_1; auto.
Qed.
