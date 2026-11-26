Require Import Coq.Lists.List.
Import ListNotations.
Require Import Coq.ZArith.ZArith.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p132_is_nested.

Local Open Scope Z_scope.

Lemma subseq_state_list_app : forall (l1 l2 : list Z) (s : Z),
  subseq_state_list s (l1 ++ l2) = subseq_state_list (subseq_state_list s l1) l2.
Proof.
  induction l1 as [| a l1' IH]; intros l2 s; simpl.
  - reflexivity.
  - rewrite (IH l2 (subseq_step s a)). reflexivity.
Qed.

Lemma subseq_state_list_singleton : forall (s c : Z),
  subseq_state_list s (cons c nil) = subseq_step s c.
Proof.
  intros s c. reflexivity.
Qed.

Lemma firstn_step_decompose : forall (n : nat) (l : list Z),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l 0 :: nil).
Proof.
  induction n; intros l Hlen.
  - destruct l as [| x xs].
    + simpl in Hlen. lia.
    + simpl. reflexivity.
  - destruct l as [| x xs].
    + simpl in Hlen. lia.
    + simpl. simpl in Hlen. f_equal. apply IHn. lia.
Qed.

Lemma subseq_state_prefix_zero : forall (l : list Z),
  subseq_state_prefix 0 l = 0.
Proof.
  intros l. unfold subseq_state_prefix. change (Z.to_nat 0) with 0%nat. simpl. reflexivity.
Qed.

Lemma subseq_state_prefix_step : forall (i : Z) (l : list Z),
  0 <= i -> i < Zlength l ->
  subseq_state_prefix (i + 1) l = subseq_step (subseq_state_prefix i l) (Znth i l 0).
Proof.
  intros i l Hi Hlen.
  unfold subseq_state_prefix, Znth.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
  2: { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_1_r. reflexivity. }
  rewrite (firstn_step_decompose (Z.to_nat i) l) by (rewrite Zlength_correct in Hlen; lia).
  rewrite subseq_state_list_app, subseq_state_list_singleton.
  reflexivity.
Qed.

Lemma subseq_state_prefix_Zlength : forall (l : list Z),
  subseq_state_prefix (Zlength l) l = subseq_state_list 0 l.
Proof.
  intros l. unfold subseq_state_prefix.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  rewrite firstn_all.
  reflexivity.
Qed.
