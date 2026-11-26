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
From SimpleC.EE.CAV.verify_20260620_03125226626_p064_vowels_count Require Import p064_vowels_count_goal.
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
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    match goal with
    | H : Znth _ (_ ++ (0 :: nil)) 0 = _ |- _ =>
        rewrite H; unfold is_regular_vowel; simpl; lia
    end.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    assert (Hstep:
      count_regular_vowels_upto (i + 1) l =
      count_regular_vowels_upto i l +
      (if is_regular_vowel (Znth i (l ++ (0 :: nil)) 0) then 1 else 0)).
    {
      unfold count_regular_vowels_upto.
      assert (Hfirstn:
        firstn (Z.to_nat (i + 1)) l =
        firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
      {
        assert (Hfirstn_succ:
          forall (n : nat) (xs : list Z),
            (n < length xs)%nat ->
            firstn (S n) xs = firstn n xs ++ (nth n xs 0 :: nil)).
        {
          induction n; intros xs Hlt; destruct xs; simpl in *; try lia.
          - reflexivity.
          - rewrite IHn by lia. reflexivity.
        }
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        rewrite Hfirstn_succ.
        - unfold Znth. reflexivity.
        - rewrite <- (Nat2Z.id (length l)).
          rewrite <- Zlength_correct.
          apply Z2Nat.inj_lt; lia.
      }
      rewrite Hfirstn.
      assert (Happ:
        forall l1 l2 : list Z,
          count_regular_vowels_list (l1 ++ l2) =
          count_regular_vowels_list l1 + count_regular_vowels_list l2).
      {
        induction l1; intros l2; simpl.
        - reflexivity.
        - rewrite IHl1. lia.
      }
      rewrite Happ. simpl.
      rewrite (app_Znth1 0 l (0 :: nil) i) by lia.
      lia.
    }
    rewrite Hstep.
    unfold is_regular_vowel.
    repeat match goal with
    | H : Znth ?i (?l ++ (0 :: nil)) 0 <> ?c |- context [Z.eqb (Znth ?i (?l ++ (0 :: nil)) 0) ?c] =>
        destruct (Z.eqb_spec (Znth i (l ++ (0 :: nil)) 0) c); try congruence; simpl
    end; lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3 : p064_vowels_count_entail_wit_3.
Proof.
  pre_process; subst; simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
    + replace i with (Zlength l) by lia; reflexivity.
    + replace i with (Zlength l) by lia.
      unfold count_regular_vowels_upto.
      replace (Z.to_nat (Zlength l)) with (length l).
      * rewrite firstn_all. reflexivity.
      * apply Nat2Z.inj.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_4_1 : p064_vowels_count_entail_wit_4_1.
Proof.
  pre_process; subst; simpl.
  assert (last_y_add l = 1).
  {
    unfold last_y_add.
    destruct (Z.eqb_spec (Zlength l) 0); try lia.
    match goal with
    | H : Znth (Zlength l - 1) (l ++ (0 :: nil)) 0 = 89 |- _ =>
        rewrite (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) in H by lia;
        unfold is_y; rewrite H; reflexivity
    end.
  }
  assert (Znth (Zlength l - 1) l 0 = 89) by
    (rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) by lia; assumption).
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; eauto; try lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_4_2 : p064_vowels_count_entail_wit_4_2.
Proof.
  pre_process; subst; simpl.
  assert (last_y_add l = 1).
  {
    unfold last_y_add.
    destruct (Z.eqb_spec (Zlength l) 0); try lia.
    match goal with
    | H : Znth (Zlength l - 1) (l ++ (0 :: nil)) 0 = 121 |- _ =>
        rewrite (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) in H by lia;
        unfold is_y; rewrite H; reflexivity
    end.
  }
  assert (Znth (Zlength l - 1) l 0 = 121) by
    (rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) by lia; assumption).
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; eauto; try lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_6_1 : p064_vowels_count_entail_wit_6_1.
Proof.
  pre_process; subst; simpl.
  assert (last_y_add l = 0).
  {
    unfold last_y_add.
    replace (Zlength l) with 0 by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; eauto; try lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_6_2 : p064_vowels_count_entail_wit_6_2.
Proof.
  pre_process; subst; simpl.
  assert (last_y_add l = 0).
  {
    unfold last_y_add.
    destruct (Z.eqb_spec (Zlength l) 0); try lia.
    match goal with
    | H121 : Znth (Zlength l - 1) (l ++ (0 :: nil)) 0 <> 121,
      H89 : Znth (Zlength l - 1) (l ++ (0 :: nil)) 0 <> 89 |- _ =>
        rewrite (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) in H121 by lia;
        rewrite (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) in H89 by lia;
        unfold is_y;
        destruct (Z.eqb_spec (Znth (Zlength l - 1) l 0) 121); try congruence;
        destruct (Z.eqb_spec (Znth (Zlength l - 1) l 0) 89); try congruence;
        reflexivity
    end.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; eauto; try lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process; subst; simpl; eauto; try lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process; subst; simpl; eauto; try lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; eauto; try lia.
    unfold problem_64_spec; lia.
Qed.
