Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import p026_remove_duplicates.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list.

Lemma In_Znth_iff : forall (x : Z) (l : list Z),
  In x l <-> exists j, 0 <= j < Zlength l /\ Znth j l 0 = x.
Proof.
  intros x l.
  split.
  - intros Hin.
    apply In_nth with (d := 0) in Hin.
    destruct Hin as [n [Hn Hnth]].
    exists (Z.of_nat n).
    split.
    + rewrite Zlength_correct. lia.
    + unfold Znth.
      destruct (Z_lt_le_dec (Z.of_nat n) 0); [lia |].
      replace (Z.to_nat (Z.of_nat n)) with n by lia.
      auto.
  - intros [j [Hj Hjth]].
    assert (Hlen: (Z.to_nat j < length l)%nat).
    { rewrite Zlength_correct in Hj. lia. }
    assert (Heq: Znth j l 0 = nth (Z.to_nat j) l 0).
    { unfold Znth. destruct (Z_lt_le_dec j 0); [lia |]. reflexivity. }
    rewrite Heq in Hjth.
    replace x with (nth (Z.to_nat j) l 0) by (symmetry; auto).
    apply nth_In; auto.
Qed.

Lemma Znth_In : forall (x : Z) (l : list Z) (i : Z),
  0 <= i < Zlength l -> Znth i l 0 = x -> In x l.
Proof.
  intros x l i Hi Hith.
  rewrite In_Znth_iff. exists i. auto.
Qed.

(* sublist helpers *)

Lemma sublist_0_0 : forall (l : list Z), sublist 0 0 l = [].
Proof. intros l; unfold sublist; simpl; reflexivity. Qed.

Lemma firstn_S : forall {A: Type} (n : nat) (l : list A) (d : A),
  (n < length l)%nat -> firstn (S n) l = firstn n l ++ [nth n l d].
Proof.
  intros A n. induction n as [|n IH]; intros l d H.
  - destruct l as [|a l]; simpl in *; try lia. reflexivity.
  - destruct l as [|a l]; simpl in *; try lia.
    specialize (IH l d ltac:(lia)).
    rewrite IH. reflexivity.
Qed.

Lemma sublist_0_S : forall (l : list Z) (i : Z),
  0 <= i < Zlength l -> sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0].
Proof.
  intros l i Hi.
  unfold sublist, Znth.
  destruct (Z_lt_le_dec i 0); [lia |].
  assert (H: Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  assert (Hlen: (Z.to_nat i < length l)%nat).
  { rewrite Zlength_correct in Hi. apply Nat2Z.inj_lt. lia. }
  rewrite H.
  rewrite (firstn_S (Z.to_nat i) l 0); auto.
Qed.

Lemma Zlength_sublist_0 : forall (l : list Z) (i : Z),
  0 <= i <= Zlength l -> Zlength (sublist 0 i l) = i.
Proof.
  intros l i Hi. apply Zlength_sublist0. auto.
Qed.

Lemma Zlength_app_one : forall (l : list Z) (x : Z),
  Zlength (l ++ [x]) = Zlength l + 1.
Proof.
  intros l x. rewrite Zlength_app. rewrite Zlength_correct. simpl.
  rewrite Zlength_correct. simpl. lia.
Qed.
