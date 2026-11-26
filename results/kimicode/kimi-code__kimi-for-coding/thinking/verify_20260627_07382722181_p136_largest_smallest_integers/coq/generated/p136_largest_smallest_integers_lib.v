Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Import ListNotations.
Open Scope Z_scope.

Require Import p136_largest_smallest_integers.
From ListLib Require Import Base.Positional.
From SimpleC.SL Require Import CommonAssertion.
Import SimpleC.SL.SeparationLogic.naive_C_Rules.
Import IntArray.
Local Open Scope sac.

Local Open Scope Z_scope.

Lemma firstn_S :
  forall (l : list Z) (n : nat) (d : Z),
    (n < length l)%nat ->
    firstn (S n) l = firstn n l ++ nth n l d :: nil.
Proof.
  induction l; intros n d H.
  - simpl in H. lia.
  - destruct n.
    + simpl. reflexivity.
    + simpl. f_equal.
      apply IHl. simpl in H. lia.
Qed.

Lemma sublist_0_Si_app :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil).
Proof.
  intros l i H.
  unfold sublist, Znth.
  assert (Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite H0.
  rewrite firstn_S with (d := 0) by (rewrite Zlength_correct in H; lia).
  simpl.
  reflexivity.
Qed.

Lemma In_app_singleton :
  forall (x y : Z) (l : list Z),
    In x (l ++ y :: nil) <-> In x l \/ x = y.
Proof.
  intros x y l.
  rewrite in_app_iff.
  split; intros [H | H];
    [left; exact H | right; simpl in H; destruct H; [symmetry; assumption | contradiction]
    | left; exact H | right; simpl; left; symmetry; assumption].
Qed.

Lemma largest_negative_state_app_nonneg :
  forall (l : list Z) (maxneg x : Z),
    largest_negative_state l maxneg ->
    x >= 0 ->
    largest_negative_state (l ++ x :: nil) maxneg.
Proof.
  intros l maxneg x H Hx.
  unfold largest_negative_state in *.
  destruct H as [[Hmax Hno] | [Hlt [Hin Hmax]]].
  - left. split; [exact Hmax |].
    intros y Hy.
    rewrite In_app_singleton in Hy.
    destruct Hy as [Hy | Hy].
    + apply Hno; exact Hy.
    + subst y. lia.
  - right. split; [exact Hlt |].
    split.
    + rewrite in_app_iff. left. exact Hin.
    + intros y Hy Hyneg.
      rewrite In_app_singleton in Hy.
      destruct Hy as [Hy | Hy].
      * specialize (Hmax y Hy Hyneg). lia.
      * subst y. lia.
Qed.

Lemma largest_negative_state_app_first_neg :
  forall (l : list Z) (x : Z),
    largest_negative_state l 0 ->
    x < 0 ->
    largest_negative_state (l ++ x :: nil) x.
Proof.
  intros l x H Hx.
  unfold largest_negative_state in *.
  destruct H as [[Hmax Hno] | [Hlt _]].
  - right. split; [lia |].
    split.
    + rewrite in_app_iff. right. simpl. left. reflexivity.
    + intros y Hy Hyneg.
      rewrite In_app_singleton in Hy.
      destruct Hy as [Hy | Hy].
      * exfalso. specialize (Hno y Hy). apply Hno. exact Hyneg.
      * subst y. lia.
  - lia.
Qed.

Lemma largest_negative_state_app_update_neg :
  forall (l : list Z) (maxneg x : Z),
    largest_negative_state l maxneg ->
    maxneg < 0 ->
    x < 0 ->
    x > maxneg ->
    largest_negative_state (l ++ x :: nil) x.
Proof.
  intros l maxneg x H Hlt Hx Hgt.
  unfold largest_negative_state in *.
  right. split; [lia |].
  split.
  - rewrite in_app_iff. right. simpl. left. reflexivity.
  - intros y Hy Hyneg.
    rewrite In_app_singleton in Hy.
    destruct Hy as [Hy | Hy].
    + destruct H as [[_ Hno] | [_ [_ Hmax]]].
      * exfalso. specialize (Hno y Hy). apply Hno. exact Hyneg.
      * specialize (Hmax y Hy Hyneg). lia.
    + subst y. lia.
Qed.

Lemma largest_negative_state_app_keep_neg :
  forall (l : list Z) (maxneg x : Z),
    largest_negative_state l maxneg ->
    maxneg < 0 ->
    x < 0 ->
    x <= maxneg ->
    largest_negative_state (l ++ x :: nil) maxneg.
Proof.
  intros l maxneg x H Hlt Hx Hle.
  unfold largest_negative_state in *.
  right. split; [lia |].
  split.
  - destruct H as [[Hmax _] | [_ [Hin _]]].
    + exfalso. lia.
    + rewrite in_app_iff. left. exact Hin.
  - intros y Hy Hyneg.
    rewrite In_app_singleton in Hy.
    destruct Hy as [Hy | Hy].
    + destruct H as [[_ Hno] | [_ [_ Hmax]]].
      * exfalso. specialize (Hno y Hy). apply Hno. exact Hyneg.
      * specialize (Hmax y Hy Hyneg). lia.
    + subst y. lia.
Qed.

Lemma smallest_positive_state_app_nonpos :
  forall (l : list Z) (minpos x : Z),
    smallest_positive_state l minpos ->
    x <= 0 ->
    smallest_positive_state (l ++ x :: nil) minpos.
Proof.
  intros l minpos x H Hx.
  unfold smallest_positive_state in *.
  destruct H as [[Hmin Hno] | [Hgt [Hin Hmin]]].
  - left. split; [exact Hmin |].
    intros y Hy.
    rewrite In_app_singleton in Hy.
    destruct Hy as [Hy | Hy].
    + apply Hno; exact Hy.
    + subst y. lia.
  - right. split; [exact Hgt |].
    split.
    + rewrite in_app_iff. left. exact Hin.
    + intros y Hy Hypos.
      rewrite In_app_singleton in Hy.
      destruct Hy as [Hy | Hy].
      * specialize (Hmin y Hy Hypos). lia.
      * subst y. lia.
Qed.

Lemma smallest_positive_state_app_first_pos :
  forall (l : list Z) (x : Z),
    smallest_positive_state l 0 ->
    x > 0 ->
    smallest_positive_state (l ++ x :: nil) x.
Proof.
  intros l x H Hx.
  unfold smallest_positive_state in *.
  destruct H as [[Hmin Hno] | [Hgt _]].
  - right. split; [lia |].
    split.
    + rewrite in_app_iff. right. simpl. left. reflexivity.
    + intros y Hy Hypos.
      rewrite In_app_singleton in Hy.
      destruct Hy as [Hy | Hy].
      * exfalso. specialize (Hno y Hy). apply Hno. exact Hypos.
      * subst y. lia.
  - lia.
Qed.

Lemma smallest_positive_state_app_update_pos :
  forall (l : list Z) (minpos x : Z),
    smallest_positive_state l minpos ->
    minpos > 0 ->
    x > 0 ->
    x < minpos ->
    smallest_positive_state (l ++ x :: nil) x.
Proof.
  intros l minpos x H Hgt Hx Hlt.
  unfold smallest_positive_state in *.
  right. split; [lia |].
  split.
  - rewrite in_app_iff. right. simpl. left. reflexivity.
  - intros y Hy Hypos.
    rewrite In_app_singleton in Hy.
    destruct Hy as [Hy | Hy].
    + destruct H as [[_ Hno] | [_ [_ Hmin]]].
      * exfalso. specialize (Hno y Hy). apply Hno. exact Hypos.
      * specialize (Hmin y Hy Hypos). lia.
    + subst y. lia.
Qed.

Lemma smallest_positive_state_app_keep_pos :
  forall (l : list Z) (minpos x : Z),
    smallest_positive_state l minpos ->
    minpos > 0 ->
    x > 0 ->
    x >= minpos ->
    smallest_positive_state (l ++ x :: nil) minpos.
Proof.
  intros l minpos x H Hgt Hx Hge.
  unfold smallest_positive_state in *.
  right. split; [lia |].
  split.
  - destruct H as [[Hmin _] | [_ [Hin _]]].
    + exfalso. lia.
    + rewrite in_app_iff. left. exact Hin.
  - intros y Hy Hypos.
    rewrite In_app_singleton in Hy.
    destruct Hy as [Hy | Hy].
    + destruct H as [[_ Hno] | [_ [_ Hmin]]].
      * exfalso. specialize (Hno y Hy). apply Hno. exact Hypos.
      * specialize (Hmin y Hy Hypos). lia.
    + subst y. lia.
Qed.

Lemma largest_negative_state_nonzero_neg :
  forall (l : list Z) (maxneg : Z),
    largest_negative_state l maxneg ->
    maxneg <> 0 ->
    maxneg < 0.
Proof.
  intros l maxneg H Hne.
  unfold largest_negative_state in H.
  destruct H as [[Hmax _] | [Hlt _]].
  - contradiction Hne.
  - exact Hlt.
Qed.

Lemma smallest_positive_state_nonzero_pos :
  forall (l : list Z) (minpos : Z),
    smallest_positive_state l minpos ->
    minpos <> 0 ->
    minpos > 0.
Proof.
  intros l minpos H Hne.
  unfold smallest_positive_state in H.
  destruct H as [[Hmin _] | [Hgt _]].
  - contradiction Hne.
  - exact Hgt.
Qed.

Lemma largest_negative_state_to_is_largest_negative :
  forall (l : list Z) (maxneg : Z),
    largest_negative_state l maxneg ->
    is_largest_negative l (neg_option_of_value maxneg).
Proof.
  intros l maxneg H.
  unfold largest_negative_state, neg_option_of_value, is_largest_negative in *.
  destruct H as [[Hmax Hno] | [Hlt [Hin Hmax]]].
  - rewrite Hmax. simpl. exact Hno.
  - destruct (Z.eq_dec maxneg 0) as [Heq | Hne].
    + rewrite Heq in Hlt. lia.
    + assert (H0 : maxneg =? 0 = false) by (rewrite Z.eqb_neq; exact Hne).
      rewrite H0. simpl.
      split; [lia |].
      split; [exact Hin |].
      exact Hmax.
Qed.

Lemma smallest_positive_state_to_is_smallest_positive :
  forall (l : list Z) (minpos : Z),
    smallest_positive_state l minpos ->
    is_smallest_positive l (pos_option_of_value minpos).
Proof.
  intros l minpos H.
  unfold smallest_positive_state, pos_option_of_value, is_smallest_positive in *.
  destruct H as [[Hmin Hno] | [Hgt [Hin Hmin]]].
  - rewrite Hmin. simpl. exact Hno.
  - destruct (Z.eq_dec minpos 0) as [Heq | Hne].
    + rewrite Heq in Hgt. lia.
    + assert (H0 : minpos =? 0 = false) by (rewrite Z.eqb_neq; exact Hne).
      rewrite H0. simpl.
      split; [lia |].
      split; [exact Hin |].
      exact Hmin.
Qed.

Lemma IntArray_store_two_to_full :
  forall (p a b : Z),
    ((p + (0 * sizeof(INT))) # Int |-> a) ** ((p + (1 * sizeof(INT))) # Int |-> b)
    |-- IntArray.full p 2 (a :: b :: nil).
Proof.
  intros p a b.
  unfold IntArray.full, store_array.
  simpl.
  cancel.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; auto.
Qed.
