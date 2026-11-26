Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p132_is_nested.

Local Open Scope Z_scope.
Import ListNotations.

Lemma firstn_S_app {A : Type} (n : nat) (l : list A) (d : A) :
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ nth n l d :: nil.
Proof.
  revert n. induction l as [|a l' IH]; intros [|n'] H; simpl in *; try lia.
  - reflexivity.
  - f_equal. apply IH. lia.
Qed.

Lemma subseq_state_list_app_step :
  forall (state : Z) (l : list Z) (c : Z),
    subseq_state_list state (l ++ c :: nil) =
    subseq_step (subseq_state_list state l) c.
Proof.
  intros state l c.
  revert state.
  induction l as [|x xs IH]; intros state; simpl.
  - reflexivity.
  - rewrite IH with (state := subseq_step state x). reflexivity.
Qed.

Lemma subseq_state_prefix_0 :
  forall (l : list Z), subseq_state_prefix 0 l = 0.
Proof.
  reflexivity.
Qed.

Lemma subseq_state_prefix_S :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    subseq_state_prefix (i + 1) l = subseq_step (subseq_state_prefix i l) (Znth i l 0).
Proof.
  intros l i Hi.
  unfold subseq_state_prefix.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite firstn_S_app with (d := 0).
  2: { rewrite Zlength_correct in Hi. lia. }
  rewrite subseq_state_list_app_step.
  reflexivity.
Qed.

Lemma subseq_state_prefix_full :
  forall (l : list Z), subseq_state_prefix (Zlength l) l = subseq_state_list 0 l.
Proof.
  intros l.
  unfold subseq_state_prefix.
  replace (Z.to_nat (Zlength l)) with (length l).
  2: { rewrite Zlength_correct. lia. }
  rewrite firstn_all.
  reflexivity.
Qed.

Lemma subseq_step_0_91 : subseq_step 0 91 = 1.
Proof. reflexivity. Qed.

Lemma subseq_step_0_not_91 :
  forall c, c <> 91 -> subseq_step 0 c = 0.
Proof.
  intros c H.
  unfold subseq_step.
  destruct (Z.eqb c 91) eqn:Heq.
  - exfalso. apply H. rewrite Z.eqb_eq in Heq. exact Heq.
  - reflexivity.
Qed.

Lemma subseq_step_1_91 : subseq_step 1 91 = 2.
Proof. reflexivity. Qed.

Lemma subseq_step_1_not_91 :
  forall c, c <> 91 -> subseq_step 1 c = 1.
Proof.
  intros c H.
  unfold subseq_step.
  rewrite Z.eqb_refl.
  destruct (Z.eqb c 91) eqn:Heq.
  - exfalso. apply H. rewrite Z.eqb_eq in Heq. exact Heq.
  - reflexivity.
Qed.

Lemma subseq_step_2_93 : subseq_step 2 93 = 3.
Proof. reflexivity. Qed.

Lemma subseq_step_2_not_93 :
  forall c, c <> 93 -> subseq_step 2 c = 2.
Proof.
  intros c H.
  unfold subseq_step.
  rewrite Z.eqb_refl.
  destruct (Z.eqb c 93) eqn:Heq.
  - exfalso. apply H. rewrite Z.eqb_eq in Heq. exact Heq.
  - reflexivity.
Qed.

Lemma subseq_step_3_93 : subseq_step 3 93 = 4.
Proof. reflexivity. Qed.

Lemma subseq_step_3_not_93 :
  forall c, c <> 93 -> subseq_step 3 c = 3.
Proof.
  intros c H.
  unfold subseq_step.
  rewrite Z.eqb_refl.
  destruct (Z.eqb c 93) eqn:Heq.
  - exfalso. apply H. rewrite Z.eqb_eq in Heq. exact Heq.
  - reflexivity.
Qed.

Lemma subseq_step_4 :
  forall c, subseq_step 4 c = 4.
Proof. intros c; unfold subseq_step; reflexivity. Qed.

Lemma problem_132_spec_true :
  forall (l : list Z),
    subseq_state_list 0 l = 4 ->
    problem_132_spec l 1.
Proof.
  intros l H.
  unfold problem_132_spec, bool_of.
  rewrite H.
  split; intros; reflexivity.
Qed.

Lemma problem_132_spec_false :
  forall (l : list Z),
    subseq_state_list 0 l <> 4 ->
    problem_132_spec l 0.
Proof.
  intros l H.
  unfold problem_132_spec, bool_of.
  split.
  - intros H0. discriminate H0.
  - intros H0. exfalso. apply H. exact H0.
Qed.
