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
From SimpleC.EE.CAV.verify_20260614_00343613174_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p080_is_happy.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil)));
     replace retval with len by lia;
     cancel (&( "n") # Int |-> len).
  entailer!.
  all: unfold happy_adjacent, happy_prefix.
  1: intros k0 Hk0; exfalso; lia.
  replace (2 - 1) with 1 by lia.
  replace (2 - 2) with 0 by lia.
  rewrite <- (app_Znth1 0 l (0 :: nil) 1 ltac:(lia)).
  rewrite <- (app_Znth1 0 l (0 :: nil) 0 ltac:(lia)).
  apply not_eq_sym.
  assumption.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  prop_apply CharArray.full_Zlength; Intros.
  assert (Zlength l = len) by (rewrite Zlength_app_cons in *; lia).
  entailer!.
  rewrite <- (app_Znth1 0 l (0 :: nil) i ltac:(lia)).
  rewrite <- (app_Znth1 0 l (0 :: nil) (i - 1) ltac:(lia)).
  assumption.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_3 : p080_is_happy_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  prop_apply CharArray.full_Zlength; Intros.
  assert (Zlength l = len) by (rewrite Zlength_app_cons in *; lia).
  entailer!.
  rewrite <- (app_Znth1 0 l (0 :: nil) i ltac:(lia)).
  rewrite <- (app_Znth1 0 l (0 :: nil) (i - 2) ltac:(lia)).
  assumption.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_4 : p080_is_happy_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  prop_apply CharArray.full_Zlength; Intros.
  assert (Zlength l = len) by (rewrite Zlength_app_cons in *; lia).
  entailer!.
  all: unfold happy_adjacent, happy_prefix, happy_window_end.
  1: {
    intros k0 Hk0.
    destruct (Z.eq_dec k0 (i + 1)).
    - subst k0.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      repeat split.
      + rewrite <- (app_Znth1 0 l (0 :: nil) i ltac:(lia)).
        rewrite <- (app_Znth1 0 l (0 :: nil) (i - 1) ltac:(lia)).
        assumption.
      + rewrite <- (app_Znth1 0 l (0 :: nil) i ltac:(lia)).
        rewrite <- (app_Znth1 0 l (0 :: nil) (i - 2) ltac:(lia)).
        assumption.
      + replace (i - 1) with (i - 1) by lia.
        apply H7; lia.
    - apply H8; lia.
  }
  replace (i + 1 - 1) with i by lia.
  replace (i + 1 - 2) with (i - 1) by lia.
  rewrite <- (app_Znth1 0 l (0 :: nil) i ltac:(lia)).
  rewrite <- (app_Znth1 0 l (0 :: nil) (i - 1) ltac:(lia)).
  assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  prop_apply CharArray.full_Zlength; Intros.
  assert (Zlength l = len) by (rewrite Zlength_app_cons in *; lia).
  entailer!.
  unfold problem_80_spec, bool_of.
  split; [lia |].
  split; [lia |].
  intros i0 Hi0 Hi2.
  unfold happy_prefix, happy_window_end in H8.
  assert (2 <= i0 + 2 < i) by lia.
  specialize (H8 (i0 + 2) ltac:(lia)).
  replace (i0 + 2 - 1) with (i0 + 1) in H8 by lia.
  replace (i0 + 2 - 2) with i0 in H8 by lia.
  repeat split; tauto.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  prop_apply CharArray.full_Zlength; Intros.
  assert (Zlength l = len) by (rewrite Zlength_app_cons in *; lia).
  entailer!.
  unfold problem_80_spec, bool_of.
  right.
  exists (i - 2).
  repeat split; [lia | lia |].
  right; left.
  symmetry.
  assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  prop_apply CharArray.full_Zlength; Intros.
  assert (Zlength l = len) by (rewrite Zlength_app_cons in *; lia).
  entailer!.
  unfold problem_80_spec, bool_of.
  right.
  exists (i - 2).
  repeat split; [lia | lia |].
  left.
  assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  entailer!.
  unfold problem_80_spec, bool_of.
  right.
  exists 0.
  repeat split; [lia | lia |].
  left.
  rewrite <- (app_Znth1 0 l (0 :: nil) 0 ltac:(lia)).
  rewrite <- (app_Znth1 0 l (0 :: nil) 1 ltac:(lia)).
  assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  entailer!.
  unfold problem_80_spec, bool_of.
  left.
  lia.
Qed.
