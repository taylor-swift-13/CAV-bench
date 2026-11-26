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
From SimpleC.EE.CAV.verify_20260630_12044326613_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.

Lemma Znth_app1_eq : forall (A : Type) (i : Z) (l : list A) (x : A),
  0 <= i < Zlength l -> Znth i (l ++ cons x nil) x = Znth i l x.
Proof.
  intros A i l x Hrange.
  unfold Znth.
  assert (Hlen : (Z.to_nat i < length l)%nat).
  { rewrite Zlength_correct in Hrange. lia. }
  rewrite app_nth1; auto.
Qed.

Lemma same_chars_prefix_extend : forall i l0 l1,
  same_chars_prefix i l0 l1 ->
  char_in (Znth i l0 0) l1 ->
  same_chars_prefix (i + 1) l0 l1.
Proof.
  unfold same_chars_prefix, char_in. intros i l0 l1 Hpref Hchar k Hk.
  destruct (Z_lt_le_dec k i).
  - apply Hpref; lia.
  - assert (k = i) by lia. subst k. exact Hchar.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process. entailer!.
  - subst retval retval_2. cancel.
  - unfold same_chars_prefix. intros. lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process. entailer!.
  assert (Znth_i_eq : Znth i (l0 ++ 0 :: nil) 0 = Znth i l0 0).
  { apply Znth_app1_eq. lia. }
  rewrite Znth_i_eq in H2.
  apply same_chars_prefix_extend; auto.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process. entailer!.
  - unfold same_chars_prefix. intros. lia.
  - assert (i = n0) by lia. subst i.
    unfold same_chars_all. rewrite H2. exact H9.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process. entailer!.
  assert (Znth_i_eq : Znth i (l1 ++ 0 :: nil) 0 = Znth i l1 0).
  { apply Znth_app1_eq. lia. }
  rewrite Znth_i_eq in H2.
  apply same_chars_prefix_extend; auto.
Qed.

Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof. Admitted.

Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof. Admitted.

Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof. Admitted.

Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process. entailer!.
  all: unfold no_zero in H8; destruct H8 as [Hlen0 Hforall0]; rewrite H3 in Hforall0.
  - apply Hforall0. lia.
  - apply Hforall0. lia.
  - exact Hforall0.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process. entailer!.
  all: unfold no_zero in H10; destruct H10 as [Hlen1 Hforall1]; rewrite H5 in Hforall1.
  - apply Hforall1. lia.
  - apply Hforall1. lia.
  - exact Hforall1.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_4_pure : p054_same_chars_partial_solve_wit_4_pure.
Proof.
  pre_process. entailer!.
  1-3: unfold no_zero in H6; destruct H6 as [Hlen1' Hforall1']; rewrite H4 in Hforall1'.
  - exact Hforall1'. lia.
  - exact Hforall1'. lia.
  - exact Hforall1'.
  - exact H3.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_6_pure : p054_same_chars_partial_solve_wit_6_pure.
Proof.
  pre_process. entailer!.
  1-3: unfold no_zero in H6; destruct H6 as [Hlen0' Hforall0']; rewrite H2 in Hforall0'.
  - exact Hforall0'. lia.
  - exact Hforall0'. lia.
  - exact Hforall0'.
  - exact H3.
  - exact H1.
Qed.
