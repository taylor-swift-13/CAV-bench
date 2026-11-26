Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.

Import ListNotations.
Local Open Scope Z_scope.

Require Import p132_is_nested.

Lemma subseq_state_list_app : forall (st : Z) (l1 l2 : list Z),
  subseq_state_list st (l1 ++ l2) = subseq_state_list (subseq_state_list st l1) l2.
Proof.
  intros st l1. revert st.
  induction l1 as [| a l1 IH]; intros st l2; simpl.
  - reflexivity.
  - apply IH.
Qed.

Lemma subseq_state_prefix_zero :
  forall (s : list Z),
    subseq_state_prefix 0 s = 0.
Proof.
  intros s.
  unfold subseq_state_prefix.
  replace (Z.to_nat 0) with 0%nat by reflexivity.
  simpl.
  reflexivity.
Qed.

Lemma firstn_S_cons : forall (A : Type) (n : nat) (l : list A) (d : A),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ nth n l d :: nil.
Proof.
  induction n as [| n IH]; intros l d Hlen.
  - destruct l as [| a rest].
    + simpl in Hlen. lia.
    + reflexivity.
  - destruct l as [| a rest].
    + simpl in Hlen. lia.
    + simpl in Hlen.
      assert (Hnr : (n < length rest)%nat) by lia.
      specialize (IH rest d Hnr).
      replace (firstn (S (S n)) (a :: rest)) with (a :: firstn (S n) rest) by reflexivity.
      replace (firstn (S n) (a :: rest)) with (a :: firstn n rest) by reflexivity.
      replace (nth (S n) (a :: rest) d) with (nth n rest d) by reflexivity.
      rewrite IH.
      reflexivity.
Qed.

Lemma subseq_state_prefix_step :
  forall (i : Z) (s : list Z),
    0 <= i -> i < Zlength s ->
    subseq_state_prefix (i + 1) s = subseq_step (subseq_state_prefix i s) (Znth i s 0).
Proof.
  intros i s Hi Hlt.
  unfold subseq_state_prefix.
  assert (Hitonat : Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite (Z2Nat.inj_add i 1) by lia. replace (Z.to_nat 1) with 1%nat by reflexivity. rewrite Nat.add_1_r. reflexivity. }
  rewrite Hitonat.
  assert (Hlen : (Z.to_nat i < length s)%nat).
  { rewrite Zlength_correct in Hlt. lia. }
  rewrite (firstn_S_cons _ (Z.to_nat i) s 0 Hlen).
  rewrite subseq_state_list_app.
  simpl.
  unfold Znth.
  reflexivity.
Qed.

Lemma subseq_state_prefix_full :
  forall (s : list Z),
    subseq_state_prefix (Zlength s) s = subseq_state_list 0 s.
Proof.
  intros s.
  unfold subseq_state_prefix.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  rewrite firstn_all.
  reflexivity.
Qed.

Lemma subseq_step_range : forall (state c : Z),
  0 <= state <= 4 -> 0 <= subseq_step state c <= 4.
Proof.
  intros state c Hr.
  unfold subseq_step.
  destruct (Z.eqb state 0) eqn:Heq0.
  - apply Z.eqb_eq in Heq0. subst. destruct (Z.eqb c 91); lia.
  - apply Z.eqb_neq in Heq0.
    destruct (Z.eqb state 1) eqn:Heq1.
    + apply Z.eqb_eq in Heq1. subst. destruct (Z.eqb c 91); lia.
    + apply Z.eqb_neq in Heq1.
      destruct (Z.eqb state 2) eqn:Heq2.
      * apply Z.eqb_eq in Heq2. subst. destruct (Z.eqb c 93); lia.
      * apply Z.eqb_neq in Heq2.
        destruct (Z.eqb state 3) eqn:Heq3.
        -- apply Z.eqb_eq in Heq3. subst. destruct (Z.eqb c 93); lia.
        -- lia.
Qed.

Lemma subseq_state_list_range : forall (st : Z) (s : list Z),
  0 <= st <= 4 -> 0 <= subseq_state_list st s <= 4.
Proof.
  intros st s. revert st.
  induction s as [| c s IH]; intros st Hr; simpl.
  - exact Hr.
  - apply IH. apply subseq_step_range. exact Hr.
Qed.

Lemma subseq_state_prefix_range : forall (i : Z) (s : list Z),
  0 <= i -> 0 <= subseq_state_prefix i s <= 4.
Proof.
  intros i s Hi. unfold subseq_state_prefix.
  apply subseq_state_list_range. lia.
Qed.
