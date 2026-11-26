Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260718_01072220355_p035_max_element Require Import p035_max_element_goal.
From SimpleC.EE.CAV.verify_20260718_01072220355_p035_max_element Require Import p035_max_element_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p035_max_element.
Local Open Scope sac.

Lemma proof_of_max_element_entail_wit_1_split_goal_1 : max_element_entail_wit_1_split_goal_1.
Proof.
  intros l_size_pre xs _ _ _ Hpre.
  unfold problem_35_pre in Hpre.
  unfold problem_35_prefix.
  destruct xs as [| x xs]; [contradiction|].
  simpl.
  split.
  - left. reflexivity.
  - intros y Hy.
    simpl in Hy.
    destruct Hy as [Hy | []].
    subst y.
    unfold Znth.
    simpl.
    lia.
Qed.

Lemma proof_of_max_element_entail_wit_1 : max_element_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - split_pures.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      exact (proof_of_max_element_entail_wit_1_split_goal_1 l_size_pre xs PreH1 PreH2 PreH3 PreH4).
Qed.

Lemma proof_of_max_element_entail_wit_2_1_split_goal_1 : max_element_entail_wit_2_1_split_goal_1.
Proof.
  intros l_size_pre xs i v Hvlt Hilt _ _ Hlen _ Hi _ [Hin Hmax].
  unfold problem_35_prefix in *.
  unfold Znth in *.
  assert (Hidx : (Z.to_nat i < length xs)%nat).
  { rewrite Zlength_correct in Hlen. lia. }
  assert (Hprefix :
    firstn (Z.to_nat (i + 1)) xs =
    firstn (Z.to_nat i) xs ++ nth (Z.to_nat i) xs 0 :: nil).
  {
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite (list_split_nth _ (Z.to_nat i) xs 0) at 1.
    2:{ exact Hidx. }
    rewrite firstn_app.
    rewrite firstn_all2.
    2:{
      rewrite length_firstn.
      rewrite Nat.min_l by lia.
      lia.
    }
    rewrite length_firstn.
    rewrite Nat.min_l by lia.
    replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
    simpl.
    reflexivity.
  }
  split.
  - rewrite Hprefix.
    apply in_or_app.
    right.
    simpl.
    auto.
  - intros x Hx.
    rewrite Hprefix in Hx.
    rewrite in_app_iff in Hx.
    destruct Hx as [Hx | Hx].
    + specialize (Hmax x Hx).
      lia.
    + simpl in Hx.
      destruct Hx as [Hx | []].
      subst x.
      lia.
Qed.

Lemma proof_of_max_element_entail_wit_2_1 : max_element_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      exact (proof_of_max_element_entail_wit_2_1_split_goal_1
        l_size_pre xs i v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_max_element_entail_wit_2_2_split_goal_1 : max_element_entail_wit_2_2_split_goal_1.
Proof.
  intros l_size_pre xs i v Hvge Hilt _ _ Hlen _ Hi _ [Hin Hmax].
  unfold problem_35_prefix in *.
  unfold Znth in *.
  assert (Hidx : (Z.to_nat i < length xs)%nat).
  { rewrite Zlength_correct in Hlen. lia. }
  assert (Hprefix :
    firstn (Z.to_nat (i + 1)) xs =
    firstn (Z.to_nat i) xs ++ nth (Z.to_nat i) xs 0 :: nil).
  {
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite (list_split_nth _ (Z.to_nat i) xs 0) at 1.
    2:{ exact Hidx. }
    rewrite firstn_app.
    rewrite firstn_all2.
    2:{
      rewrite length_firstn.
      rewrite Nat.min_l by lia.
      lia.
    }
    rewrite length_firstn.
    rewrite Nat.min_l by lia.
    replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
    simpl.
    reflexivity.
  }
  split.
  - rewrite Hprefix.
    apply in_or_app.
    left.
    exact Hin.
  - intros x Hx.
    rewrite Hprefix in Hx.
    rewrite in_app_iff in Hx.
    destruct Hx as [Hx | Hx].
    + specialize (Hmax x Hx).
      lia.
    + simpl in Hx.
      destruct Hx as [Hx | []].
      subst x.
      lia.
Qed.

Lemma proof_of_max_element_entail_wit_2_2 : max_element_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      exact (proof_of_max_element_entail_wit_2_2_split_goal_1
        l_size_pre xs i v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_max_element_return_wit_1_split_goal_1 : max_element_return_wit_1_split_goal_1.
Proof.
  intros l_size_pre xs i v Hige _ _ Hlen _ _ Hile [Hin Hmax].
  unfold problem_35_prefix in *.
  unfold problem_35_spec.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  rewrite firstn_all2 in Hin.
  2:{ rewrite Zlength_correct in Hlen. lia. }
  rewrite firstn_all2 in Hmax.
  2:{ rewrite Zlength_correct in Hlen. lia. }
  split; auto.
Qed.

Lemma proof_of_max_element_return_wit_1 : max_element_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre xs).
  - dump_pre_spatial.
    exact (proof_of_max_element_return_wit_1_split_goal_1
      l_size_pre xs i v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed.
