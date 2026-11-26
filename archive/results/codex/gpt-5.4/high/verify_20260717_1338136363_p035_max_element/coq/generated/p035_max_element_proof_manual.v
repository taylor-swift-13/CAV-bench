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
Require Import SimpleC.StdLib.string_lib.
From SimpleC.EE.CAV.verify_20260717_1338136363_p035_max_element Require Import p035_max_element_goal.
From SimpleC.EE.CAV.verify_20260717_1338136363_p035_max_element Require Import p035_max_element_proof_auto.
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
  unfold problem_35_prefix.
  destruct xs as [|x xs].
  - exfalso. apply Hpre. reflexivity.
  - simpl. split.
    + left. reflexivity.
    + intros y Hy.
      simpl in Hy.
      destruct Hy as [Hy | Hy].
      * subst y. apply Z.le_refl.
      * contradiction.
Qed.

Lemma proof_of_max_element_entail_wit_1 : max_element_entail_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    pose proof proof_of_max_element_entail_wit_1_split_goal_1 as H.
    cbv delta [max_element_entail_wit_1_split_goal_1] in H.
    specialize (H l_size_pre xs PreH1 PreH2 PreH3 PreH4).
    exact H.
Qed.

Lemma proof_of_max_element_entail_wit_2_1_split_goal_1 : max_element_entail_wit_2_1_split_goal_1.
Proof.
  intros l_size_pre xs current i Hcur Hi_lt _ _ Hlen _ Hi_ge _ Hprefix.
  unfold problem_35_prefix in *.
  destruct Hprefix as [Hin Hle].
  assert (Hrange : 0 <= i < Zlength xs).
  {
    split.
    - lia.
    - rewrite Hlen. exact Hi_lt.
  }
  change (In current (sublist 0 i xs)) in Hin.
  change (forall x : Z, In x (sublist 0 i xs) -> x <= current) in Hle.
  split.
  - change (In current (sublist 0 (i + 1) xs)).
    rewrite (helper_sublist_snoc_Z xs i 0) by exact Hrange.
    apply in_or_app. left. exact Hin.
  - intros x Hx.
    change (In x (sublist 0 (i + 1) xs)) in Hx.
    rewrite (helper_sublist_snoc_Z xs i 0) in Hx by exact Hrange.
    apply in_app_or in Hx.
    destruct Hx as [Hx | Hx].
    + apply Hle. exact Hx.
    + simpl in Hx.
      destruct Hx as [Hx | Hx].
      * subst x. lia.
      * contradiction.
Qed.

Lemma proof_of_max_element_entail_wit_2_1 : max_element_entail_wit_2_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    pose proof proof_of_max_element_entail_wit_2_1_split_goal_1 as H.
    cbv delta [max_element_entail_wit_2_1_split_goal_1] in H.
    specialize (H l_size_pre xs current i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
    exact H.
Qed.

Lemma proof_of_max_element_entail_wit_2_2_split_goal_1 : max_element_entail_wit_2_2_split_goal_1.
Proof.
  intros l_size_pre xs current i Hcur Hi_lt _ _ Hlen _ Hi_ge _ Hprefix.
  unfold problem_35_prefix in *.
  destruct Hprefix as [Hin Hle].
  assert (Hrange : 0 <= i < Zlength xs).
  {
    split.
    - lia.
    - rewrite Hlen. exact Hi_lt.
  }
  change (forall x : Z, In x (sublist 0 i xs) -> x <= current) in Hle.
  split.
  - change (In (Znth i xs 0) (sublist 0 (i + 1) xs)).
    rewrite (helper_sublist_snoc_Z xs i 0) by exact Hrange.
    apply in_or_app. right. simpl. left. reflexivity.
  - intros x Hx.
    change (In x (sublist 0 (i + 1) xs)) in Hx.
    rewrite (helper_sublist_snoc_Z xs i 0) in Hx by exact Hrange.
    apply in_app_or in Hx.
    destruct Hx as [Hx | Hx].
    + specialize (Hle _ Hx). lia.
    + simpl in Hx.
      destruct Hx as [Hx | Hx].
      * subst x. lia.
      * contradiction.
Qed.

Lemma proof_of_max_element_entail_wit_2_2 : max_element_entail_wit_2_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    pose proof proof_of_max_element_entail_wit_2_2_split_goal_1 as H.
    cbv delta [max_element_entail_wit_2_2_split_goal_1] in H.
    specialize (H l_size_pre xs current i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
    exact H.
Qed.

Lemma proof_of_max_element_return_wit_1_split_goal_1 : max_element_return_wit_1_split_goal_1.
Proof.
  intros l_size_pre xs current i Hi_ge_lsize _ _ Hlen _ Hi_ge1 Hi_le Hprefix.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  unfold problem_35_prefix in Hprefix.
  unfold problem_35_spec.
  destruct Hprefix as [Hin Hle].
  assert (Hlen_nat : length xs = Z.to_nat l_size_pre).
  {
    apply Nat2Z.inj.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    exact Hlen.
  }
  rewrite firstn_all2 in Hin by (rewrite Hlen_nat; lia).
  rewrite firstn_all2 in Hle by (rewrite Hlen_nat; lia).
  split.
  - exact Hin.
  - intros x Hx. apply Hle. exact Hx.
Qed.

Lemma proof_of_max_element_return_wit_1 : max_element_return_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    pose proof proof_of_max_element_return_wit_1_split_goal_1 as H.
    cbv delta [max_element_return_wit_1_split_goal_1] in H.
    specialize (H l_size_pre xs current i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
    exact H.
Qed.
