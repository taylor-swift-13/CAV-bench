Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
Require Import Lia.
From AUXLib Require Import ListLib.
From ListLib.General Require Import Length.
Require Import p058_common.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list.

Lemma sublist_0_S :
  forall (l : list Z) i,
    0 <= i < Zlength l ->
    sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil.
Proof.
  intros l i Hi.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  reflexivity.
Qed.

Lemma In_Znth_iff :
  forall (x : Z) (l : list Z),
    In x l <-> exists j, 0 <= j < Zlength l /\ Znth j l 0 = x.
Proof.
  intros x l. constructor.
  - intros HIn.
    induction l as [|h t IH]; simpl in HIn.
    + contradiction.
    + destruct HIn as [HIn | HIn].
      * exists (0%Z). constructor.
        { pose proof (Zlength_nonneg t). rewrite Zlength_cons. lia. }
        { subst; auto. }
      * apply IH in HIn as [j [Hj Hj_x]].
        exists (j + 1). constructor.
        { pose proof (Zlength_nonneg t). rewrite Zlength_cons. lia. }
        { rewrite Znth_pos_cons; [ | lia]. replace (j + 1 - 1) with j by lia. auto. }
  - intros [j [Hj Hj_x]].
    revert j Hj Hj_x.
    induction l as [|h t IH]; intros; [rewrite Zlength_nil in Hj; lia |].
    destruct (Z.eq_dec j 0).
    + subst. simpl in Hj_x. left. auto.
    + right. apply IH with (j := j - 1).
      * pose proof (Zlength_nonneg t). rewrite Zlength_cons in Hj. lia.
      * rewrite Znth_pos_cons in Hj_x; [ | lia]. auto.
Qed.

Lemma common_values_aux_incl :
  forall seen rest l2 x,
    In x seen -> In x (common_values_aux seen rest l2).
Proof.
  intros seen rest l2 x Hin.
  revert seen Hin.
  induction rest as [|y ys IH]; intros; simpl; auto.
  destruct (in_dec Z.eq_dec y seen); auto.
  destruct (in_dec Z.eq_dec y l2); auto.
  apply IH.
  apply in_or_app; auto.
Qed.

Lemma common_values_aux_app :
  forall (seen rest1 rest2 l2 : list Z),
    common_values_aux seen (rest1 ++ rest2) l2 =
    common_values_aux (common_values_aux seen rest1 l2) rest2 l2.
Proof.
  intros seen rest1 rest2 l2.
  revert seen rest2.
  induction rest1 as [|x xs IH]; intros.
  - reflexivity.
  - simpl.
    destruct (in_dec Z.eq_dec x seen) as [Hin | Hnotin].
    + apply IH.
    + destruct (in_dec Z.eq_dec x l2).
      * rewrite (IH (seen ++ x :: nil) rest2).
        simpl.
        reflexivity.
      * apply IH.
Qed.

Lemma common_values_aux_In :
  forall seen rest l2 x,
    In x (common_values_aux seen rest l2) <->
    (In x seen \/ (In x rest /\ In x l2)).
Proof.
  intros seen rest l2 x.
  revert seen x.
  induction rest as [|y ys IH]; intros; simpl.
  { split; [intros; left; auto | intros [H | [H _]]; auto; contradiction]. }
  destruct (in_dec Z.eq_dec y seen) as [Hin_s | Hnotin_s].
  { rewrite IH. split; intros H.
    - destruct H as [H | [H1 H2]].
      + left. exact H.
      + right. split; [right; exact H1 | exact H2].
    - destruct H as [H | [H1 H2]].
      + left. exact H.
      + apply in_inv in H1. destruct H1 as [H1 | H1].
        * subst. left. exact Hin_s.
        * right. split; [exact H1 | exact H2]. }
  destruct (in_dec Z.eq_dec y l2) as [Hin_l2 | Hnotin_l2].
  { rewrite IH. split; intros H.
    - destruct H as [H | [H1 H2]].
      + apply in_app_or in H as [H | H].
        * left. exact H.
        * simpl in H. destruct H as [H | []]. subst.
          right. split; [left; reflexivity | exact Hin_l2].
      + right. split; [right; exact H1 | exact H2].
    - destruct H as [H | [H1 H2]].
      + left. apply in_or_app. left. exact H.
      + apply in_inv in H1. destruct H1 as [H1 | H1].
        * subst. left. apply in_or_app. simpl. auto.
        * right. split; [exact H1 | exact H2]. }
  rewrite IH. split; intros H.
  - destruct H as [H | [H1 H2]].
    + left. exact H.
    + right. split; [right; exact H1 | exact H2].
  - destruct H as [H | [H1 H2]].
    + left. exact H.
    + apply in_inv in H1. destruct H1 as [H1 | H1].
      * subst. contradiction.
      * right. split; [exact H1 | exact H2].
Qed.

Lemma common_values_In :
  forall l1 l2 x,
    In x (common_values l1 l2) <-> (In x l1 /\ In x l2).
Proof.
  intros l1 l2 x.
  unfold common_values.
  rewrite common_values_aux_In.
  simpl. tauto.
Qed.

Lemma common_values_aux_NoDup :
  forall seen rest l2,
    NoDup seen ->
    NoDup (common_values_aux seen rest l2).
Proof.
  intros seen rest l2 Hnd.
  revert seen Hnd.
  induction rest as [|y ys IH]; intros; simpl; auto.
  destruct (in_dec Z.eq_dec y seen) as [Hin | Hnotin]; auto.
  destruct (in_dec Z.eq_dec y l2) as [Hin_l2 | Hnotin_l2]; auto.
  apply IH.
  apply NoDup_app.
  - exact Hnd.
  - constructor; [simpl; tauto | constructor].
  - intros x Hx1 Hx2. simpl in Hx2. destruct Hx2 as [Hx2 | []].
    subst. auto.
Qed.

Lemma common_values_NoDup :
  forall l1 l2,
    NoDup (common_values l1 l2).
Proof.
  intros.
  unfold common_values.
  apply common_values_aux_NoDup.
  constructor.
Qed.

Lemma common_values_aux_app_singleton :
  forall seen rest x l2,
    common_values_aux seen (rest ++ x :: nil) l2 =
    let seen' := common_values_aux seen rest l2 in
    if in_dec Z.eq_dec x seen' then seen'
    else if in_dec Z.eq_dec x l2 then seen' ++ x :: nil
    else seen'.
Proof.
  intros.
  rewrite common_values_aux_app.
  simpl.
  reflexivity.
Qed.

Lemma common_values_step_in :
  forall l1 l2 i,
    0 <= i < Zlength l1 ->
    let x := Znth i l1 0 in
    let prev := common_values (sublist 0 i l1) l2 in
    In x l2 ->
    ~ In x prev ->
    common_values (sublist 0 (i + 1) l1) l2 = prev ++ x :: nil.
Proof.
  intros l1 l2 i Hi x prev Hinl2 Hnotin.
  subst x prev.
  rewrite sublist_0_S; auto.
  unfold common_values at 1.
  rewrite common_values_aux_app_singleton.
  unfold common_values.
  destruct (in_dec Z.eq_dec (Znth i l1 0) (common_values_aux [] (sublist 0 i l1) l2));
    [exfalso; apply Hnotin; auto | ].
  destruct (in_dec Z.eq_dec (Znth i l1 0) l2); [reflexivity | contradiction].
Qed.

Lemma common_values_step_not_in :
  forall l1 l2 i,
    0 <= i < Zlength l1 ->
    let x := Znth i l1 0 in
    let prev := common_values (sublist 0 i l1) l2 in
    (~ In x l2 \/ In x prev) ->
    common_values (sublist 0 (i + 1) l1) l2 = prev.
Proof.
  intros l1 l2 i Hi x prev H.
  subst x prev.
  rewrite sublist_0_S; auto.
  unfold common_values at 1.
  rewrite common_values_aux_app_singleton.
  unfold common_values.
  destruct (in_dec Z.eq_dec (Znth i l1 0) (common_values_aux [] (sublist 0 i l1) l2));
    [reflexivity | ].
  destruct (in_dec Z.eq_dec (Znth i l1 0) l2);
    [exfalso; destruct H as [H | H]; [contradiction | contradiction] | reflexivity].
Qed.

Lemma problem_58_spec_perm :
  forall l1 l2 output sorted_l,
    output = common_values l1 l2 ->
    Permutation output sorted_l ->
    Sorted Z.le sorted_l ->
    problem_58_spec l1 l2 sorted_l.
Proof.
  intros l1 l2 output sorted_l Heq Hperm Hsort.
  subst output.
  unfold problem_58_spec.
  split; [ | split].
  - intros x. split; intros Hx.
    + apply Permutation_sym in Hperm.
      pose proof (@Permutation_in Z sorted_l (common_values l1 l2) x Hperm Hx) as Hx'.
      apply common_values_In in Hx'.
      auto.
    + apply common_values_In in Hx.
      apply (@Permutation_in Z (common_values l1 l2) sorted_l x Hperm).
      exact Hx.
  - auto.
  - apply (@Permutation_NoDup Z (common_values l1 l2) sorted_l Hperm).
    apply common_values_NoDup.
Qed.
