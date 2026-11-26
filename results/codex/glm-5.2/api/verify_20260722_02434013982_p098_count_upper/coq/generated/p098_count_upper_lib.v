Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p098_count_upper.

Import ListNotations.
Local Open Scope Z_scope.

(* === Non-negativity and bound of count_upper_even_upto_nat === *)

Lemma count_upper_even_upto_nat_nonneg : forall n l,
  0 <= count_upper_even_upto_nat n l.
Proof.
  induction n as [| n' IH]; intros l; simpl.
  - lia.
  - destruct (andb (is_even_index (Z.of_nat n')) (is_upper_vowel (Znth (Z.of_nat n') l 0))).
    + pose proof (IH l). lia.
    + apply IH.
Qed.

Lemma count_upper_even_upto_nat_le : forall n l,
  count_upper_even_upto_nat n l <= Z.of_nat n.
Proof.
  induction n as [| n' IH]; intros l; simpl.
  - lia.
  - destruct (andb (is_even_index (Z.of_nat n')) (is_upper_vowel (Znth (Z.of_nat n') l 0))).
    + pose proof (IH l). lia.
    + pose proof (IH l). lia.
Qed.

(* === Step lemma for count_upper_even_upto === *)

Lemma Zto_nat_S : forall i, 0 <= i -> Z.to_nat (i + 1) = S (Z.to_nat i).
Proof.
  intros i Hi.
  rewrite Z2Nat.inj_add by lia.
  simpl. lia.
Qed.

Lemma count_upper_even_upto_step : forall i l,
  0 <= i ->
  count_upper_even_upto (i + 1) l =
  count_upper_even_upto i l +
  (if andb (is_even_index i) (is_upper_vowel (Znth i l 0)) then 1 else 0).
Proof.
  intros i l Hi.
  unfold count_upper_even_upto.
  rewrite Zto_nat_S by lia.
  simpl.
  rewrite Z2Nat.id by lia.
  destruct (andb (is_even_index i) (is_upper_vowel (Znth i l 0))).
  - lia.
  - lia.
Qed.

Lemma count_upper_even_upto_zero : forall l,
  count_upper_even_upto 0 l = 0.
Proof.
  intros l. unfold count_upper_even_upto. simpl. lia.
Qed.

Lemma count_upper_even_upto_nonneg : forall i l,
  0 <= count_upper_even_upto i l.
Proof.
  intros i l. unfold count_upper_even_upto.
  apply count_upper_even_upto_nat_nonneg.
Qed.

Lemma count_upper_even_upto_le : forall i l,
  0 <= i -> count_upper_even_upto i l <= i.
Proof.
  intros i l Hi.
  unfold count_upper_even_upto.
  pose proof (count_upper_even_upto_nat_le (Z.to_nat i) l) as Hle.
  rewrite Z2Nat.id in Hle by lia.
  exact Hle.
Qed.

(* === is_even_index and Z.modulo relationship === *)

Lemma rem_eq_mod_2 : forall i, 0 <= i -> Z.rem i 2 = Z.modulo i 2.
Proof.
  intros i Hi.
  assert (H2ne : (2%Z) <> 0) by lia.
  pose proof (Z.quot_rem i 2 H2ne) as Hqr.
  pose proof (Z.div_mod i 2 H2ne) as Hdm.
  assert (Hq : Z.quot i 2 = Z.div i 2).
  { pose proof (Z.quot_div i 2 H2ne) as Hqd.
    rewrite Hqd.
    destruct i as [|p|p].
    - reflexivity.
    - replace (Z.sgn (Zpos p)) with 1%Z by reflexivity.
      replace (Z.sgn 2%Z) with 1%Z by reflexivity.
      replace (Z.abs (Zpos p)) with (Zpos p) by reflexivity.
      replace (Z.abs 2%Z) with 2%Z by reflexivity.
      lia.
    - lia. }
  lia.
Qed.

Lemma is_even_index_mod_true : forall i,
  0 <= i -> Z.modulo i 2 = 0 -> is_even_index i = true.
Proof.
  intros i Hi Hmod.
  unfold is_even_index.
  rewrite (rem_eq_mod_2 i Hi).
  rewrite Hmod.
  reflexivity.
Qed.

Lemma is_even_index_mod_false : forall i,
  0 <= i -> Z.modulo i 2 <> 0 -> is_even_index i = false.
Proof.
  intros i Hi Hmod.
  unfold is_even_index.
  rewrite (rem_eq_mod_2 i Hi).
  assert (H2pos : 0 < 2) by lia.
  pose proof (Z.mod_bound_pos i 2 Hi H2pos) as Hmb.
  destruct (Z.modulo i 2) eqn:E; try lia.
Qed.

(* === is_upper_vowel evaluation === *)

Lemma is_upper_vowel_65 : is_upper_vowel 65 = true.
Proof. unfold is_upper_vowel. reflexivity. Qed.
Lemma is_upper_vowel_69 : is_upper_vowel 69 = true.
Proof. unfold is_upper_vowel. simpl. reflexivity. Qed.
Lemma is_upper_vowel_73 : is_upper_vowel 73 = true.
Proof. unfold is_upper_vowel. simpl. reflexivity. Qed.
Lemma is_upper_vowel_79 : is_upper_vowel 79 = true.
Proof. unfold is_upper_vowel. simpl. reflexivity. Qed.
Lemma is_upper_vowel_85 : is_upper_vowel 85 = true.
Proof. unfold is_upper_vowel. simpl. reflexivity. Qed.

Lemma is_upper_vowel_false : forall v,
  v <> 65 -> v <> 69 -> v <> 73 -> v <> 79 -> v <> 85 ->
  is_upper_vowel v = false.
Proof.
  intros v H1 H2 H3 H4 H5.
  unfold is_upper_vowel.
  destruct (Z.eqb v 65) eqn:E1.
  { apply Z.eqb_eq in E1. exfalso. apply H1. exact E1. }
  destruct (Z.eqb v 69) eqn:E2.
  { apply Z.eqb_eq in E2. exfalso. apply H2. exact E2. }
  destruct (Z.eqb v 73) eqn:E3.
  { apply Z.eqb_eq in E3. exfalso. apply H3. exact E3. }
  destruct (Z.eqb v 79) eqn:E4.
  { apply Z.eqb_eq in E4. exfalso. apply H4. exact E4. }
  destruct (Z.eqb v 85) eqn:E5.
  { apply Z.eqb_eq in E5. exfalso. apply H5. exact E5. }
  reflexivity.
Qed.

(* === count_upper_even_from_app === *)

Lemma count_upper_even_from_app : forall j l1 l2,
  count_upper_even_from j (l1 ++ l2) =
  count_upper_even_from j l1 + count_upper_even_from (j + Zlength l1) l2.
Proof.
  intros j l1 l2. revert j l2.
  induction l1 as [| x xs IH]; intros j l2.
  - rewrite app_nil_l, Zlength_nil.
    cbn [count_upper_even_from].
    replace (j + 0%Z) with j by lia.
    lia.
  - change ((x :: xs) ++ l2) with (x :: (xs ++ l2)).
    cbn [count_upper_even_from].
    rewrite (IH (j + 1) l2).
    rewrite Zlength_cons.
    replace (j + Z.succ (Zlength xs)) with (j + 1 + Zlength xs) by lia.
    lia.
Qed.

(* === firstn S decomposition === *)

Lemma firstn_S_app : forall (A : Type) (n : nat) (l : list A) (d : A),
  (S n <= length l)%nat ->
  firstn (S n) l = firstn n l ++ [nth n l d].
Proof.
  intros A n.
  induction n as [| n' IH]; intros l d Hlen.
  - destruct l as [| a l'].
    + inversion Hlen.
    + reflexivity.
  - destruct l as [| a l'].
    + inversion Hlen.
    + change (firstn (S (S n')) (a :: l')) with (a :: firstn (S n') l').
      change (firstn (S n') (a :: l')) with (a :: firstn n' l').
      change (nth (S n') (a :: l') d) with (nth n' l' d).
      assert (Hlen' : (S n' <= length l')%nat) by (simpl in Hlen; lia).
      rewrite (IH l' d Hlen').
      reflexivity.
Qed.

(* === Main equivalence: count_upper_even_upto (Zlength l) l = count_upper_even_from 0 l === *)

Lemma count_upper_even_upto_nat_firstn : forall n l,
  (n <= length l)%nat ->
  count_upper_even_upto_nat n l = count_upper_even_from 0 (firstn n l).
Proof.
  induction n as [| n' IH]; intros l Hlen.
  - reflexivity.
  - cbn [count_upper_even_upto_nat].
    rewrite IH by lia.
    pose proof (firstn_S_app Z n' l 0%Z Hlen) as Hf.
    rewrite Hf.
    rewrite count_upper_even_from_app.
    assert (Hfl : (length (firstn n' l) = n')%nat).
    { pose proof (length_firstn n' l) as Hfl'.
      rewrite Nat.min_l in Hfl' by lia.
      exact Hfl'. }
    rewrite Zlength_correct, Hfl.
    replace (0 + Z.of_nat n') with (Z.of_nat n') by lia.
    cbn [count_upper_even_from].
    unfold Znth. rewrite Nat2Z.id.
    destruct (andb (is_even_index (Z.of_nat n')) (is_upper_vowel (nth n' l 0%Z))).
    + lia.
    + lia.
Qed.

Lemma count_upper_even_upto_from_eq : forall l,
  count_upper_even_upto (Zlength l) l = count_upper_even_from 0 l.
Proof.
  intros l.
  unfold count_upper_even_upto.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  pose proof (count_upper_even_upto_nat_firstn (length l) l (le_n (length l))) as H.
  rewrite firstn_all in H.
  exact H.
Qed.

(* === Znth app lemma wrapper === *)

Lemma Znth_app1 : forall (l : list Z) (l' : list Z) (i : Z),
  0 <= i -> i < Zlength l -> Znth i (l ++ l') 0 = Znth i l 0.
Proof.
  intros l l' i Hi Hlt.
  apply app_Znth1. lia.
Qed.

(* === Direct Z.rem versions (QCP uses Z.rem for C %) === *)

Lemma is_even_index_rem_true : forall i,
  Z.rem i 2 = 0 -> is_even_index i = true.
Proof.
  intros i Hrem. unfold is_even_index. rewrite Hrem. reflexivity.
Qed.

Lemma is_even_index_rem_false : forall i,
  Z.rem i 2 <> 0 -> is_even_index i = false.
Proof.
  intros i Hrem. unfold is_even_index. apply Z.eqb_neq. exact Hrem.
Qed.
