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
Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.CAV.verify_20260617_2305288718_p054_same_chars.deps Require Import string_bridge p054_same_chars.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite H, H2.
    cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
    cancel (((&("len0"))) # Int |-> n0).
    cancel (((&("len1"))) # Int |-> n1).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold same_chars_prefix, char_in.
    intros k Hk.
    lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold same_chars_prefix, char_in in *.
    repeat match goal with
    | Hlen : Zlength l0 = n0 |- _ => rewrite Hlen in *
    | Hlen : n0 = Zlength l0 |- _ => rewrite <- Hlen in *
    end.
    intros k Hk.
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + assert (0 <= i < Zlength l0) by lia.
      rewrite app_Znth1 in H2 by assumption.
      exact H2.
    + apply H14; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  assert (i = n0) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    + dump_pre_spatial.
      unfold same_chars_all, same_chars_prefix, char_in in *.
      intros k Hk.
      apply H8; lia.
    + dump_pre_spatial.
      unfold same_chars_prefix, char_in.
      intros k Hk.
      lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold same_chars_prefix, char_in in *.
    repeat match goal with
    | Hlen : Zlength l1 = n1 |- _ => rewrite Hlen in *
    | Hlen : n1 = Zlength l1 |- _ => rewrite <- Hlen in *
    end.
    intros k Hk.
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + assert (0 <= i < Zlength l1) by lia.
      rewrite app_Znth1 in H2 by assumption.
      exact H2.
    + apply H14; lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure :
  p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process.
  unfold no_zero in *.
  entailer!.
  - intros k Hk.
    match goal with
    | Hnz : forall i : Z, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ =>
        apply Hnz; lia
    end.
  - split.
    + match goal with
      | Hnz : forall i : Z, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
    + match goal with
      | Hnz : forall i : Z, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure :
  p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process.
  unfold no_zero in *.
  entailer!.
  - intros k Hk.
    match goal with
    | Hnz : forall i : Z, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ =>
        apply Hnz; lia
    end.
  - split.
    + match goal with
      | Hnz : forall i : Z, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
    + match goal with
      | Hnz : forall i : Z, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_4_pure :
  p054_same_chars_partial_solve_wit_4_pure.
Proof.
  pre_process.
  unfold no_zero in *.
  entailer!.
  - intros k Hk.
    match goal with
    | Hnz : forall i : Z, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ =>
        apply Hnz; lia
    end.
  - split.
    + match goal with
      | Hnz : forall i : Z, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
    + match goal with
      | Hnz : forall i : Z, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_6_pure :
  p054_same_chars_partial_solve_wit_6_pure.
Proof.
  pre_process.
  unfold no_zero in *.
  entailer!.
  - intros k Hk.
    match goal with
    | Hnz : forall i : Z, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ =>
        apply Hnz; lia
    end.
  - split.
    + match goal with
      | Hnz : forall i : Z, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
    + match goal with
      | Hnz : forall i : Z, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
Qed.
