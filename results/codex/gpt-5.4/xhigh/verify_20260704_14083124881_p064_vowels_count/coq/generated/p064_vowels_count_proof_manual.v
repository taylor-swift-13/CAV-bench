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
From SimpleC.EE.CAV.verify_20260704_14083124881_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval. cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
    | H : context [Znth i (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hsnoc : forall prefix x,
      count_regular_vowels_list (prefix ++ x :: nil) =
      count_regular_vowels_list prefix + (if is_regular_vowel x then 1 else 0)).
    {
      intros prefix x.
      induction prefix as [| a prefix IH]; simpl.
      - lia.
      - rewrite IH. destruct (is_regular_vowel a); lia.
    }
    assert (Hvowel : is_regular_vowel (Znth i l 0) = false).
    {
      unfold is_regular_vowel.
      repeat rewrite Bool.orb_false_iff.
      repeat split; apply Z.eqb_neq; assumption.
    }
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 i l) |- _ =>
        rewrite Hcount;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite (sublist_single 0 i l) by lia;
        rewrite Hsnoc
    end.
    rewrite Hvowel.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto.
    assert (Hi : i = len) by lia.
    subst i.
    repeat match goal with
    | H : context [Znth (len - 1) (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    rewrite (sublist_self l len) in H11 by exact (eq_sym H4).
    rewrite H11.
    unfold problem_64_spec, last_y_add.
    rewrite H4.
    replace (Z.eqb len 0) with false by (symmetry; apply Z.eqb_neq; lia).
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto.
    assert (Hi : i = len) by lia.
    subst i.
    repeat match goal with
    | H : context [Znth (len - 1) (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    rewrite (sublist_self l len) in H12 by exact (eq_sym H5).
    rewrite H12.
    unfold problem_64_spec, last_y_add.
    rewrite H5.
    replace (Z.eqb len 0) with false by (symmetry; apply Z.eqb_neq; lia).
    repeat match goal with
    | H : Znth _ _ _ = _ |- _ => rewrite H
    end.
    match goal with
    | |- context [if ?b then 1 else 0] =>
        let b' := eval vm_compute in b in change b with b'
    end.
    cbn.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto.
    assert (Hlen0 : len = 0) by lia.
    assert (Hi0 : i = 0) by lia.
    subst len i.
    match goal with
    | Hlen : Zlength l = 0 |- _ =>
        apply Zlength_nil_inv in Hlen;
        subst l
    end.
    match goal with
    | Hcount : count = count_regular_vowels_list (sublist 0 0 nil) |- _ =>
        rewrite (Zsublist_nil nil 0 0) in Hcount by lia;
        simpl in Hcount;
        subst count
    end.
    unfold problem_64_spec, last_y_add.
    simpl.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto.
    assert (Hi : i = len) by lia.
    subst i.
    repeat match goal with
    | H : context [Znth (len - 1) (app l (0 :: nil)) 0] |- _ =>
        rewrite app_Znth1 in H by lia
    end.
    assert (Hy : is_y (Znth (len - 1) l 0) = false).
    {
      unfold is_y.
      repeat rewrite Bool.orb_false_iff.
      repeat split; apply Z.eqb_neq; assumption.
    }
    rewrite (sublist_self l len) in H12 by exact (eq_sym H5).
    rewrite H12.
    unfold problem_64_spec, last_y_add.
    rewrite H5.
    replace (Z.eqb len 0) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite Hy.
    lia.
Qed.
