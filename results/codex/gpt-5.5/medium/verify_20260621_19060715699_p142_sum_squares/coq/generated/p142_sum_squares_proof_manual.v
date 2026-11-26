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
From SimpleC.EE.CAV.verify_20260621_19060715699_p142_sum_squares Require Import p142_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p142_sum_squares.
Local Open Scope sac.

Lemma proof_of_p142_sum_squares_safety_wit_6 : p142_sum_squares_safety_wit_6.
Proof.
  pre_process; entailer!;
    unfold sum_squares_int_range, transformed_value in *;
    destruct H7 as [Hrange _];
    specialize (Hrange i ltac:(lia));
    rewrite H in Hrange; simpl in Hrange;
    destruct Hrange as [_ [_ [Hlo Hhi]]];
    subst sum; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process; entailer!;
    unfold sum_squares_int_range in *;
    destruct H7 as [Hrange _];
    specialize (Hrange i ltac:(lia));
    destruct Hrange as [[Hlo Hhi] _];
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process; entailer!;
    unfold sum_squares_int_range, transformed_value in *;
    destruct H8 as [Hrange _];
    specialize (Hrange i ltac:(lia));
    assert (Hmod3 : Z.eqb (i % 3) 0 = false) by (apply Z.eqb_neq; exact H0);
    assert (Hmod4 : Z.eqb (i % 4) 0 = true) by (apply Z.eqb_eq; exact H);
    rewrite Hmod3 in Hrange; rewrite Hmod4 in Hrange;
    destruct Hrange as [_ [_ [Hlo Hhi]]];
    subst sum; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process; entailer!;
    unfold sum_squares_int_range in *;
    destruct H8 as [Hrange _];
    specialize (Hrange i ltac:(lia));
    destruct Hrange as [_ [[Hlo Hhi] _]];
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process; entailer!;
    unfold sum_squares_int_range in *;
    destruct H8 as [Hrange _];
    specialize (Hrange i ltac:(lia));
    destruct Hrange as [[Hlo Hhi] _];
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_17 : p142_sum_squares_safety_wit_17.
Proof.
  pre_process; entailer!;
    unfold sum_squares_int_range, transformed_value in *;
    destruct H8 as [Hrange _];
    specialize (Hrange i ltac:(lia));
    assert (Hmod3 : Z.eqb (i % 3) 0 = false) by (apply Z.eqb_neq; exact H0);
    assert (Hmod4 : Z.eqb (i % 4) 0 = false) by (apply Z.eqb_neq; exact H);
    rewrite Hmod3 in Hrange; rewrite Hmod4 in Hrange;
    destruct Hrange as [_ [_ [Hlo Hhi]]];
    subst sum; lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_1 : p142_sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_1 : p142_sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  unfold transformed_prefix_sum in *.
  rewrite sublist_split with (mid := i) by lia.
  rewrite (sublist_single 0 i input_l) by lia.
  rewrite H8.
  entailer!.
  remember (sublist 0 i input_l) as prefix.
  assert (Hlen : Zlength prefix = i) by
    (subst prefix; rewrite Zlength_sublist; lia).
  assert (Happ : forall (l : list Z) (start x : Z),
    transformed_sum_from (l ++ x :: nil) start =
    transformed_sum_from l start + transformed_value (start + Zlength l) x).
  {
    induction l as [| a l IH]; intros start x; simpl.
    - rewrite Zlength_nil.
      replace (start + 0) with start by lia.
      rewrite Z.add_0_r.
      reflexivity.
    - rewrite IH.
      rewrite Zlength_cons.
      replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
      rewrite Z.add_assoc.
      reflexivity.
  }
  rewrite Happ.
  replace (0 + Zlength prefix) with i by lia.
  unfold transformed_value.
  assert (Hmod3 : Z.eqb (i % 3) 0 = true) by (apply Z.eqb_eq; exact H).
  rewrite Hmod3.
  lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  unfold transformed_prefix_sum in *.
  rewrite sublist_split with (mid := i) by lia.
  rewrite (sublist_single 0 i input_l) by lia.
  rewrite H9.
  entailer!.
  remember (sublist 0 i input_l) as prefix.
  assert (Hlen : Zlength prefix = i) by
    (subst prefix; rewrite Zlength_sublist; lia).
  assert (Happ : forall (l : list Z) (start x : Z),
    transformed_sum_from (l ++ x :: nil) start =
    transformed_sum_from l start + transformed_value (start + Zlength l) x).
  {
    induction l as [| a l IH]; intros start x; simpl.
    - rewrite Zlength_nil.
      replace (start + 0) with start by lia.
      rewrite Z.add_0_r.
      reflexivity.
    - rewrite IH.
      rewrite Zlength_cons.
      replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
      rewrite Z.add_assoc.
      reflexivity.
  }
  rewrite Happ.
  replace (0 + Zlength prefix) with i by lia.
  unfold transformed_value.
  assert (Hmod3 : Z.eqb (i % 3) 0 = false) by (apply Z.eqb_neq; exact H0).
  assert (Hmod4 : Z.eqb (i % 4) 0 = true) by (apply Z.eqb_eq; exact H).
  rewrite Hmod3, Hmod4.
  lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  unfold transformed_prefix_sum in *.
  rewrite sublist_split with (mid := i) by lia.
  rewrite (sublist_single 0 i input_l) by lia.
  rewrite H9.
  entailer!.
  remember (sublist 0 i input_l) as prefix.
  assert (Hlen : Zlength prefix = i) by
    (subst prefix; rewrite Zlength_sublist; lia).
  assert (Happ : forall (l : list Z) (start x : Z),
    transformed_sum_from (l ++ x :: nil) start =
    transformed_sum_from l start + transformed_value (start + Zlength l) x).
  {
    induction l as [| a l IH]; intros start x; simpl.
    - rewrite Zlength_nil.
      replace (start + 0) with start by lia.
      rewrite Z.add_0_r.
      reflexivity.
    - rewrite IH.
      rewrite Zlength_cons.
      replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
      rewrite Z.add_assoc.
      reflexivity.
  }
  rewrite Happ.
  replace (0 + Zlength prefix) with i by lia.
  unfold transformed_value.
  assert (Hmod3 : Z.eqb (i % 3) 0 = false) by (apply Z.eqb_neq; exact H0).
  assert (Hmod4 : Z.eqb (i % 4) 0 = false) by (apply Z.eqb_neq; exact H).
  rewrite Hmod3, Hmod4.
  lia.
Qed.

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  unfold problem_142_spec, transformed_prefix_sum in *.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  rewrite H4 in H7.
  rewrite sublist_self in H7 by lia.
  entailer!.
Qed.
