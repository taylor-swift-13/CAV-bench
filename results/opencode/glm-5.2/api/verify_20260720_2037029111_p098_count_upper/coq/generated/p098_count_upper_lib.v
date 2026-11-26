Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p098_count_upper.
Import ListNotations.
Local Open Scope Z_scope.

Lemma Znth_succ_cons : forall (i : Z) (x : Z) (xs : list Z) (d : Z),
  0 <= i -> Znth (Z.succ i) (x :: xs) d = Znth i xs d.
Proof.
  intros i x xs d Hi.
  pose proof (Znth_cons d (Z.succ i) x xs) as H.
  rewrite H by lia.
  f_equal. lia.
Qed.

Lemma Znth_app_cons0 : forall (l : list Z) (i : Z),
  0 <= i -> i < Zlength l -> Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros l i Hi Hlen.
  apply app_Znth1. lia.
Qed.

Lemma count_upper_even_upto_zero : forall l,
  count_upper_even_upto 0 l = 0.
Proof.
  intros l. reflexivity.
Qed.

Lemma count_upper_even_upto_succ : forall i l,
  0 <= i ->
  count_upper_even_upto (Z.succ i) l =
  count_upper_even_upto i l +
  (if is_even_index i && is_upper_vowel (Znth i l 0) then 1 else 0).
Proof.
  intros i l Hi.
  unfold count_upper_even_upto.
  rewrite Z2Nat.inj_succ by lia.
  simpl.
  rewrite Z2Nat.id by lia.
  destruct (is_even_index i && is_upper_vowel (Znth i l 0)); simpl; lia.
Qed.

Lemma count_upper_even_upto_nat_bound : forall n l,
  0 <= count_upper_even_upto_nat n l <= Z.of_nat n.
Proof.
  induction n as [| n IH]; intros l.
  - simpl. lia.
  - simpl.
    destruct (andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l 0))) eqn:E.
    + specialize (IH l). lia.
    + specialize (IH l). lia.
Qed.

Lemma count_upper_even_upto_bound : forall i l,
  0 <= i ->
  0 <= count_upper_even_upto i l <= i.
Proof.
  intros i l Hi.
  unfold count_upper_even_upto.
  pose proof (count_upper_even_upto_nat_bound (Z.to_nat i) l) as Hbound.
  rewrite Z2Nat.id in Hbound by lia.
  split; lia.
Qed.

Lemma count_upper_even_from_firstn_succ : forall n l idx,
  count_upper_even_from idx (firstn (S n) l) =
  count_upper_even_from idx (firstn n l) +
  (if is_even_index (idx + Z.of_nat n) && is_upper_vowel (Znth (Z.of_nat n) l 0)
   then 1 else 0).
Proof.
  induction n as [| n IH]; intros l idx.
  - destruct l as [| x xs].
    + assert (Hf1: firstn (S 0) (@nil Z) = @nil Z) by reflexivity.
      assert (Hf2: firstn 0 (@nil Z) = @nil Z) by reflexivity.
      rewrite Hf1, Hf2.
      assert (Hce: count_upper_even_from idx (@nil Z) = 0) by reflexivity.
      rewrite Hce.
      assert (Huv: is_upper_vowel (Znth (Z.of_nat 0) (@nil Z) 0) = false) by reflexivity.
      rewrite Huv. rewrite Bool.andb_false_r. simpl. lia.
    + assert (Hf1: firstn (S 0) (x :: xs) = x :: @nil Z) by reflexivity.
      assert (Hf2: firstn 0 (x :: xs) = @nil Z) by reflexivity.
      rewrite Hf1, Hf2.
      assert (Hz: Znth (Z.of_nat 0) (x :: xs) 0 = x) by reflexivity.
      rewrite Hz.
      replace (idx + Z.of_nat 0) with idx by lia.
      simpl.
      destruct (is_even_index idx && is_upper_vowel x) eqn:E; simpl; lia.
  - destruct l as [| x xs].
    + assert (Hf1: firstn (S (S n)) (@nil Z) = @nil Z) by reflexivity.
      assert (Hf2: firstn (S n) (@nil Z) = @nil Z) by reflexivity.
      rewrite Hf1, Hf2.
      assert (Hce: count_upper_even_from idx (@nil Z) = 0) by reflexivity.
      rewrite Hce.
      assert (Huv: is_upper_vowel (Znth (Z.of_nat (S n)) (@nil Z) 0) = false).
      { unfold Znth. rewrite Nat2Z.id. simpl. reflexivity. }
      rewrite Huv. rewrite Bool.andb_false_r. simpl. lia.
    + assert (Hf1: firstn (S (S n)) (x :: xs) = x :: firstn (S n) xs) by reflexivity.
      assert (Hf2: firstn (S n) (x :: xs) = x :: firstn n xs) by reflexivity.
      rewrite Hf1, Hf2.
      assert (HZnth: Znth (Z.of_nat (S n)) (x :: xs) 0 = Znth (Z.of_nat n) xs 0).
      { rewrite Nat2Z.inj_succ. rewrite Znth_succ_cons by lia. reflexivity. }
      rewrite HZnth.
      change (count_upper_even_from idx (x :: firstn (S n) xs))
        with ((if is_even_index idx && is_upper_vowel x then 1 else 0) + count_upper_even_from (idx + 1) (firstn (S n) xs)).
      change (count_upper_even_from idx (x :: firstn n xs))
        with ((if is_even_index idx && is_upper_vowel x then 1 else 0) + count_upper_even_from (idx + 1) (firstn n xs)).
      assert (HIH := IH xs (idx + 1)).
      rewrite HIH.
      assert (Hidx: (idx + 1) + Z.of_nat n = idx + Z.of_nat (S n)).
      { rewrite Nat2Z.inj_succ. lia. }
      rewrite Hidx.
      lia.
Qed.

Lemma count_upper_even_upto_nat_firstn : forall n l,
  count_upper_even_upto_nat n l = count_upper_even_from 0 (firstn n l).
Proof.
  induction n as [| n IH]; intros l.
  - simpl. reflexivity.
  - cbn [count_upper_even_upto_nat].
    rewrite IH.
    rewrite count_upper_even_from_firstn_succ.
    assert (Hadd: 0 + Z.of_nat n = Z.of_nat n) by lia.
    rewrite Hadd.
    match goal with
    | |- context[if ?b then _ else _] => destruct b eqn:E
    end; cbn; lia.
Qed.

Lemma Zlength_to_nat_length : forall (l : list Z), Z.to_nat (Zlength l) = length l.
Proof.
  intros l. rewrite Zlength_correct. apply Nat2Z.id.
Qed.

Lemma count_upper_even_upto_eq_from : forall l,
  count_upper_even_upto (Zlength l) l = count_upper_even_from 0 l.
Proof.
  intros l.
  unfold count_upper_even_upto.
  rewrite Zlength_to_nat_length.
  rewrite count_upper_even_upto_nat_firstn.
  rewrite firstn_all.
  reflexivity.
Qed.

Lemma is_even_index_true_iff : forall i,
  is_even_index i = true <-> Z.rem i 2 = 0.
Proof.
  intros i. unfold is_even_index. split.
  - intro H. apply Z.eqb_eq in H. exact H.
  - intro H. apply Z.eqb_eq. exact H.
Qed.

Lemma is_upper_vowel_false : forall x,
  x <> 65 -> x <> 69 -> x <> 73 -> x <> 79 -> x <> 85 ->
  is_upper_vowel x = false.
Proof.
  intros x H65 H69 H73 H79 H85.
  unfold is_upper_vowel.
  assert (E65 : (x =? 65) = false) by (apply Z.eqb_neq; exact H65).
  assert (E69 : (x =? 69) = false) by (apply Z.eqb_neq; exact H69).
  assert (E73 : (x =? 73) = false) by (apply Z.eqb_neq; exact H73).
  assert (E79 : (x =? 79) = false) by (apply Z.eqb_neq; exact H79).
  assert (E85 : (x =? 85) = false) by (apply Z.eqb_neq; exact H85).
  rewrite E65, E69, E73, E79, E85. reflexivity.
Qed.

Lemma is_upper_vowel_true : forall x,
  is_upper_vowel x = true -> x = 65 \/ x = 69 \/ x = 73 \/ x = 79 \/ x = 85.
Proof.
  intros x H.
  destruct (Z.eq_dec x 65) as [H65 | H65].
  - left. exact H65.
  - destruct (Z.eq_dec x 69) as [H69 | H69].
    + right; left. exact H69.
    + destruct (Z.eq_dec x 73) as [H73 | H73].
      * right; right; left. exact H73.
      * destruct (Z.eq_dec x 79) as [H79 | H79].
        -- right; right; right; left. exact H79.
        -- destruct (Z.eq_dec x 85) as [H85 | H85].
           ++ right; right; right; right. exact H85.
           ++ exfalso.
              pose proof (is_upper_vowel_false x H65 H69 H73 H79 H85) as Huv.
              rewrite Huv in H. discriminate H.
Qed.
