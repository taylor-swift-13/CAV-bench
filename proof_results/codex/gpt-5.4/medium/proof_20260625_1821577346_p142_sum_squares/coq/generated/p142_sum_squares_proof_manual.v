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
From SimpleC.EE.CAV.proof_20260625_1821577346_p142_sum_squares Require Import p142_sum_squares_goal.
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
  pre_process.
  match goal with
  | H : sum_squares_int_range _ |- _ =>
      destruct H as [Hrange _]
  end.
  specialize (Hrange i ltac:(lia)).
  simpl in Hrange.
  destruct Hrange as [_ [_ Hbound]].
  repeat match goal with
  | Hsum : _ = transformed_prefix_sum _ _ |- _ =>
      rewrite Hsum in Hbound
  end.
  unfold transformed_value in Hbound.
  rewrite H in Hbound.
  simpl in Hbound.
  entailer!.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process.
  match goal with
  | H : sum_squares_int_range _ |- _ =>
      destruct H as [Hrange _]
  end.
  specialize (Hrange i ltac:(lia)).
  simpl in Hrange.
  destruct Hrange as [Hsq _].
  entailer!.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process.
  match goal with
  | H : sum_squares_int_range _ |- _ =>
      destruct H as [Hrange _]
  end.
  specialize (Hrange i ltac:(lia)).
  simpl in Hrange.
  destruct Hrange as [_ [_ Hbound]].
  repeat match goal with
  | Hsum : _ = transformed_prefix_sum _ _ |- _ =>
      rewrite Hsum in Hbound
  end.
  unfold transformed_value in Hbound.
  match goal with
  | Hneq3 : _ % 3 <> 0 |- _ =>
      apply Z.eqb_neq in Hneq3;
      rewrite Hneq3 in Hbound
  end.
  match goal with
  | Heq4 : _ % 4 = 0 |- _ =>
      apply Z.eqb_eq in Heq4;
      rewrite Heq4 in Hbound
  end.
  simpl in Hbound.
  entailer!.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process.
  match goal with
  | H : sum_squares_int_range _ |- _ =>
      destruct H as [Hrange _]
  end.
  specialize (Hrange i ltac:(lia)).
  simpl in Hrange.
  destruct Hrange as [_ [Hcube _]].
  entailer!.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process.
  match goal with
  | H : sum_squares_int_range _ |- _ =>
      destruct H as [Hrange _]
  end.
  specialize (Hrange i ltac:(lia)).
  simpl in Hrange.
  destruct Hrange as [Hsq _].
  entailer!.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_17 : p142_sum_squares_safety_wit_17.
Proof.
  pre_process.
  match goal with
  | H : sum_squares_int_range _ |- _ =>
      destruct H as [Hrange _]
  end.
  specialize (Hrange i ltac:(lia)).
  simpl in Hrange.
  destruct Hrange as [_ [_ Hbound]].
  repeat match goal with
  | Hsum : _ = transformed_prefix_sum _ _ |- _ =>
      rewrite Hsum in Hbound
  end.
  unfold transformed_value in Hbound.
  match goal with
  | Hneq3 : _ % 3 <> 0 |- _ =>
      apply Z.eqb_neq in Hneq3;
      rewrite Hneq3 in Hbound
  end.
  match goal with
  | Hneq4 : _ % 4 <> 0 |- _ =>
      apply Z.eqb_neq in Hneq4;
      rewrite Hneq4 in Hbound
  end.
  entailer!.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_1 : p142_sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_1 : p142_sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  repeat match goal with
  | Hsum : _ = transformed_prefix_sum _ _ |- _ =>
      rewrite Hsum
  end.
  unfold transformed_prefix_sum.
  rewrite (sublist_split 0 (i + 1) i input_l) by lia.
  rewrite (sublist_single 0 i input_l) by lia.
  assert (Hsnoc :
    forall pref start x,
      transformed_sum_from (pref ++ x :: nil) start =
      transformed_sum_from pref start +
      transformed_value (start + Zlength pref) x).
  {
    induction pref as [| a pref IH]; intros start x; simpl.
    - rewrite Zlength_nil. replace (start + 0) with start by lia. lia.
    - rewrite IH.
      rewrite Zlength_cons.
      unfold Z.succ.
      replace (start + (Zlength pref + 1)) with (start + 1 + Zlength pref) by lia.
      rewrite Z.add_assoc.
      reflexivity.
  }
  rewrite Hsnoc.
  rewrite Zlength_sublist by lia.
  replace (0 + (i - 0)) with i by lia.
  unfold transformed_value.
  rewrite H.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  repeat match goal with
  | Hsum : _ = transformed_prefix_sum _ _ |- _ =>
      rewrite Hsum
  end.
  unfold transformed_prefix_sum.
  rewrite (sublist_split 0 (i + 1) i input_l) by lia.
  rewrite (sublist_single 0 i input_l) by lia.
  assert (Hsnoc :
    forall pref start x,
      transformed_sum_from (pref ++ x :: nil) start =
      transformed_sum_from pref start +
      transformed_value (start + Zlength pref) x).
  {
    induction pref as [| a pref IH]; intros start x; simpl.
    - rewrite Zlength_nil. replace (start + 0) with start by lia. lia.
    - rewrite IH.
      rewrite Zlength_cons.
      unfold Z.succ.
      replace (start + (Zlength pref + 1)) with (start + 1 + Zlength pref) by lia.
      rewrite Z.add_assoc.
      reflexivity.
  }
  rewrite Hsnoc.
  rewrite Zlength_sublist by lia.
  replace (0 + (i - 0)) with i by lia.
  unfold transformed_value.
  match goal with
  | Hneq3 : _ % 3 <> 0 |- _ =>
      apply Z.eqb_neq in Hneq3;
      rewrite Hneq3
  end.
  match goal with
  | Heq4 : _ % 4 = 0 |- _ =>
      apply Z.eqb_eq in Heq4;
      rewrite Heq4
  end.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  entailer!.
  repeat match goal with
  | Hsum : _ = transformed_prefix_sum _ _ |- _ =>
      rewrite Hsum
  end.
  unfold transformed_prefix_sum.
  rewrite (sublist_split 0 (i + 1) i input_l) by lia.
  rewrite (sublist_single 0 i input_l) by lia.
  assert (Hsnoc :
    forall pref start x,
      transformed_sum_from (pref ++ x :: nil) start =
      transformed_sum_from pref start +
      transformed_value (start + Zlength pref) x).
  {
    induction pref as [| a pref IH]; intros start x; simpl.
    - rewrite Zlength_nil. replace (start + 0) with start by lia. lia.
    - rewrite IH.
      rewrite Zlength_cons.
      unfold Z.succ.
      replace (start + (Zlength pref + 1)) with (start + 1 + Zlength pref) by lia.
      rewrite Z.add_assoc.
      reflexivity.
  }
  rewrite Hsnoc.
  rewrite Zlength_sublist by lia.
  replace (0 + (i - 0)) with i by lia.
  unfold transformed_value.
  match goal with
  | Hneq3 : _ % 3 <> 0 |- _ =>
      apply Z.eqb_neq in Hneq3;
      rewrite Hneq3
  end.
  match goal with
  | Hneq4 : _ % 4 <> 0 |- _ =>
      apply Z.eqb_neq in Hneq4;
      rewrite Hneq4
  end.
  reflexivity.
Qed.

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_142_spec.
  repeat match goal with
  | Hsum : _ = transformed_prefix_sum _ _ |- _ =>
      rewrite Hsum
  end.
  assert (i = lst_size_pre) by lia.
  subst i.
  repeat match goal with
  | Hlen : _ = Zlength _ |- _ =>
      rewrite Hlen
  end.
  unfold transformed_prefix_sum.
  unfold sublist.
  simpl.
  rewrite firstn_all2.
  - reflexivity.
  - rewrite Zlength_correct.
    lia.
Qed.
