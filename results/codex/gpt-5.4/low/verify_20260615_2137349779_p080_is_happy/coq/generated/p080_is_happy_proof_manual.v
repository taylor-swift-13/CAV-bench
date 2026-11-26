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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p080_is_happy.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_entail_wit_2 :
  forall (s_pre: Z) (len: Z) (l: list Z) (s: Z) (retval: Z),
  “ ((Znth 0 (app l (cons 0 nil)) 0) <> (Znth 1 (app l (cons 0 nil)) 0)) ”
  && “ (retval >= 3) ”
  && “ (retval = len) ”
  && “ forall (k_2: Z), (((0 <= k_2) /\ (k_2 < len)) -> ((Znth k_2 l 0) <> 0)) ”
  && “ (0 <= len) ”
  && “ (len < INT_MAX) ”
  && “ ((Zlength l) = len) ”
  && “ forall (k_3: Z), (((0 <= k_3) /\ (k_3 < len)) -> ((Znth k_3 l 0) <> 0)) ”
  && (CharArray.full s (len + 1) (app l (cons 0 nil)))
  ** ((( &( "n" ) )) # Int |-> retval)
  ** ((( &( "s" ) )) # Ptr |-> s)
  |--
  “ (0 <= len) ”
  && “ (len < INT_MAX) ”
  && “ ((Zlength l) = len) ”
  && “ (problem_80_pre l) ”
  && “ (ascii_range l) ”
  && “ forall (k: Z), (((0 <= k) /\ (k < len)) -> ((Znth k l 0) <> 0)) ”
  && “ (2 <= 2) ”
  && “ (2 <= len) ”
  && “ (happy_prefix 2 l) ”
  && “ (happy_adjacent 2 l) ”
  && ((( &( "s" ) )) # Ptr |-> s_pre)
  ** ((( &( "n" ) )) # Int |-> len)
  ** (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Proof.
  pre_process.
  split_pure_spatial; [cancel|].
  repeat match goal with
  | |- _ /\ _ => split
  | |- problem_80_pre _ => exact I
  | |- ascii_range _ => unfold ascii_range; intros ? ?; apply H6; lia
  | |- happy_prefix _ _ => unfold happy_prefix; intros ? ?; lia
  | |- happy_adjacent _ _ => unfold happy_adjacent; exact H
  | |- _ => lia
  end.
  Show.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_3 :
  forall (s_pre: Z) (len: Z) (l: list Z) (i: Z),
  “ ((Znth i (app l (cons 0 nil)) 0) <> (Znth (i - 2) (app l (cons 0 nil)) 0)) ”
  && “ ((Znth i (app l (cons 0 nil)) 0) <> (Znth (i - 1) (app l (cons 0 nil)) 0)) ”
  && “ (i < len) ”
  && “ (0 <= len) ”
  && “ (len < INT_MAX) ”
  && “ (3 <= len) ”
  && “ ((Zlength l) = len) ”
  && “ (problem_80_pre l) ”
  && “ (ascii_range l) ”
  && “ forall (k: Z), (((0 <= k) /\ (k < len)) -> ((Znth k l 0) <> 0)) ”
  && “ (2 <= i) ”
  && “ (i <= len) ”
  && “ (happy_prefix i l) ”
  && “ (happy_adjacent i l) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil)))
  |--
  “ (0 <= len) ”
  && “ (len < INT_MAX) ”
  && “ ((Zlength l) = len) ”
  && “ (problem_80_pre l) ”
  && “ (ascii_range l) ”
  && “ forall (k: Z), (((0 <= k) /\ (k < len)) -> ((Znth k l 0) <> 0)) ”
  && “ (2 <= (i + 1)) ”
  && “ ((i + 1) <= len) ”
  && “ (happy_prefix (i + 1) l) ”
  && “ (happy_adjacent (i + 1) l) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Proof.
  pre_process.
  split_pure_spatial; [cancel|].
  repeat match goal with
  | |- _ /\ _ => split
  | |- happy_prefix _ _ =>
      unfold happy_prefix in *; intros k Hk;
      destruct (Z.eq_dec k i) as [-> | Hneq];
      [unfold happy_window_end, happy_adjacent in *; repeat split; auto|apply H11; lia]
  | |- happy_adjacent _ _ => unfold happy_adjacent in *; exact H
  | |- _ => lia
  end.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 :
  forall (s_pre: Z) (len: Z) (l: list Z) (i: Z),
  “ (i >= len) ”
  && “ (0 <= len) ”
  && “ (len < INT_MAX) ”
  && “ (3 <= len) ”
  && “ ((Zlength l) = len) ”
  && “ (problem_80_pre l) ”
  && “ (ascii_range l) ”
  && “ forall (k_2: Z), (((0 <= k_2) /\ (k_2 < len)) -> ((Znth k_2 l 0) <> 0)) ”
  && “ (2 <= i) ”
  && “ (i <= len) ”
  && “ (happy_prefix i l) ”
  && “ (happy_adjacent i l) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil)))
  |--
  “ forall (k: Z), (((0 <= k) /\ (k < len)) -> ((Znth k l 0) <> 0)) ”
  && “ (problem_80_spec l 1) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Proof.
  pre_process.
  entailer!.
  unfold problem_80_spec, bool_of.
  replace (Z.eqb 1 1) with true by reflexivity.
  split; [lia|].
  intros k Hk1 Hk2.
  assert (Hrange : 2 <= k + 2 < i) by lia.
  unfold happy_prefix in H10.
  specialize (H10 (k + 2) Hrange).
  unfold happy_window_end in H10.
  destruct H10 as [H21 [H20 H10]].
  repeat split.
  - exact H10.
  - intro Heq. apply H20. symmetry. exact Heq.
  - exact H21.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 :
  forall (s_pre: Z) (len: Z) (l: list Z) (i: Z),
  “ ((Znth i (app l (cons 0 nil)) 0) = (Znth (i - 2) (app l (cons 0 nil)) 0)) ”
  && “ ((Znth i (app l (cons 0 nil)) 0) <> (Znth (i - 1) (app l (cons 0 nil)) 0)) ”
  && “ (i < len) ”
  && “ (0 <= len) ”
  && “ (len < INT_MAX) ”
  && “ (3 <= len) ”
  && “ ((Zlength l) = len) ”
  && “ (problem_80_pre l) ”
  && “ (ascii_range l) ”
  && “ forall (k_2: Z), (((0 <= k_2) /\ (k_2 < len)) -> ((Znth k_2 l 0) <> 0)) ”
  && “ (2 <= i) ”
  && “ (i <= len) ”
  && “ (happy_prefix i l) ”
  && “ (happy_adjacent i l) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil)))
  |--
  “ forall (k: Z), (((0 <= k) /\ (k < len)) -> ((Znth k l 0) <> 0)) ”
  && “ (problem_80_spec l 0) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Proof.
  pre_process.
  entailer!.
  unfold problem_80_spec, bool_of.
  replace (Z.eqb 0 1) with false by reflexivity.
  right.
  exists (i - 2).
  repeat split; try lia.
  right. left. exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 :
  forall (s_pre: Z) (len: Z) (l: list Z) (i: Z),
  “ ((Znth i (app l (cons 0 nil)) 0) = (Znth (i - 1) (app l (cons 0 nil)) 0)) ”
  && “ (i < len) ”
  && “ (0 <= len) ”
  && “ (len < INT_MAX) ”
  && “ (3 <= len) ”
  && “ ((Zlength l) = len) ”
  && “ (problem_80_pre l) ”
  && “ (ascii_range l) ”
  && “ forall (k_2: Z), (((0 <= k_2) /\ (k_2 < len)) -> ((Znth k_2 l 0) <> 0)) ”
  && “ (2 <= i) ”
  && “ (i <= len) ”
  && “ (happy_prefix i l) ”
  && “ (happy_adjacent i l) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil)))
  |--
  “ forall (k: Z), (((0 <= k) /\ (k < len)) -> ((Znth k l 0) <> 0)) ”
  && “ (problem_80_spec l 0) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Proof.
  pre_process.
  entailer!.
  unfold problem_80_spec, bool_of.
  replace (Z.eqb 0 1) with false by reflexivity.
  right.
  exists (i - 1).
  repeat split; try lia.
  left. exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 :
  forall (s_pre: Z) (len: Z) (l: list Z) (s: Z) (retval: Z),
  “ ((Znth 0 (app l (cons 0 nil)) 0) = (Znth 1 (app l (cons 0 nil)) 0)) ”
  && “ (retval >= 3) ”
  && “ (retval = len) ”
  && “ forall (k_2: Z), (((0 <= k_2) /\ (k_2 < len)) -> ((Znth k_2 l 0) <> 0)) ”
  && “ (0 <= len) ”
  && “ (len < INT_MAX) ”
  && “ ((Zlength l) = len) ”
  && “ forall (k_3: Z), (((0 <= k_3) /\ (k_3 < len)) -> ((Znth k_3 l 0) <> 0)) ”
  && (CharArray.full s (len + 1) (app l (cons 0 nil)))
  |--
  “ forall (k: Z), (((0 <= k) /\ (k < len)) -> ((Znth k l 0) <> 0)) ”
  && “ (problem_80_spec l 0) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Proof.
  pre_process.
  entailer!.
  unfold problem_80_spec, bool_of.
  replace (Z.eqb 0 1) with false by reflexivity.
  right.
  exists 0.
  repeat split; try lia.
  left. exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 :
  forall (s_pre: Z) (len: Z) (l: list Z) (s: Z) (retval: Z),
  “ (retval < 3) ”
  && “ (retval = len) ”
  && “ forall (k_2: Z), (((0 <= k_2) /\ (k_2 < len)) -> ((Znth k_2 l 0) <> 0)) ”
  && “ (0 <= len) ”
  && “ (len < INT_MAX) ”
  && “ ((Zlength l) = len) ”
  && “ forall (k_3: Z), (((0 <= k_3) /\ (k_3 < len)) -> ((Znth k_3 l 0) <> 0)) ”
  && (CharArray.full s (len + 1) (app l (cons 0 nil)))
  |--
  “ forall (k: Z), (((0 <= k) /\ (k < len)) -> ((Znth k l 0) <> 0)) ”
  && “ (problem_80_spec l 0) ”
  && (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Proof.
  pre_process.
  entailer!.
  unfold problem_80_spec, bool_of.
  replace (Z.eqb 0 1) with false by reflexivity.
  left.
  lia.
Qed.
