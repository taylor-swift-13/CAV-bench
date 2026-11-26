Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
Require Import p026_remove_duplicates.

Import ListNotations.
Local Open Scope Z_scope.

Lemma seen_values_aux_snoc_in :
  forall seen prefix x,
    In x (seen_values_aux seen prefix) ->
    seen_values_aux seen (prefix ++ [x]) = seen_values_aux seen prefix.
Proof.
  intros seen prefix x Hin.
  revert seen x Hin.
  induction prefix as [| y ys IH]; intros seen x Hin; simpl in *.
  - destruct (in_dec Z.eq_dec x seen); [reflexivity | contradiction].
  - destruct (in_dec Z.eq_dec y seen) as [Hyseen | Hynoseen].
    + apply IH. exact Hin.
    + apply IH. exact Hin.
Qed.

Lemma seen_values_aux_snoc_notin :
  forall seen prefix x,
    ~ In x (seen_values_aux seen prefix) ->
    seen_values_aux seen (prefix ++ [x]) = seen_values_aux seen prefix ++ [x].
Proof.
  intros seen prefix x Hnot.
  revert seen x Hnot.
  induction prefix as [| y ys IH]; intros seen x Hnot; simpl in *.
  - destruct (in_dec Z.eq_dec x seen); [contradiction | reflexivity].
  - destruct (in_dec Z.eq_dec y seen) as [Hyseen | Hynoseen].
    + apply IH. exact Hnot.
    + apply IH. exact Hnot.
Qed.

Lemma seen_values_snoc_in :
  forall prefix x,
    In x (seen_values prefix) ->
    seen_values (prefix ++ [x]) = seen_values prefix.
Proof.
  intros prefix x.
  exact (seen_values_aux_snoc_in [] prefix x).
Qed.

Lemma seen_values_snoc_notin :
  forall prefix x,
    ~ In x (seen_values prefix) ->
    seen_values (prefix ++ [x]) = seen_values prefix ++ [x].
Proof.
  intros prefix x.
  exact (seen_values_aux_snoc_notin [] prefix x).
Qed.

Lemma duplicate_values_snoc_dup :
  forall seen dups prefix x,
    In x (duplicate_values seen dups prefix) ->
    duplicate_values seen dups (prefix ++ [x]) = duplicate_values seen dups prefix.
Proof.
  intros seen dups prefix x Hin.
  revert seen dups x Hin.
  induction prefix as [| y ys IH]; intros seen dups x Hin; simpl in *.
  - destruct (in_dec Z.eq_dec x dups); [reflexivity | contradiction].
  - destruct (in_dec Z.eq_dec y dups) as [Hydup | Hynodup].
    + apply IH; exact Hin.
    + destruct (in_dec Z.eq_dec y seen); apply IH; exact Hin.
Qed.

Lemma duplicate_values_snoc_seen_not_dup :
  forall seen dups prefix x,
    (forall v, In v dups -> In v seen) ->
    In x (seen_values_aux seen prefix) ->
    ~ In x (duplicate_values seen dups prefix) ->
    duplicate_values seen dups (prefix ++ [x]) =
    duplicate_values seen dups prefix ++ [x].
Proof.
  intros seen dups prefix x Hsub Hseen Hdup.
  revert seen dups x Hsub Hseen Hdup.
  induction prefix as [| y ys IH]; intros seen dups x Hsub Hseen Hdup; simpl in *.
  - destruct (in_dec Z.eq_dec x dups) as [Hxdup | Hxdup].
    + contradiction.
    + destruct (in_dec Z.eq_dec x seen) as [Hxseen | Hxseen].
      * reflexivity.
      * contradiction.
  - destruct (in_dec Z.eq_dec y dups) as [Hydup | Hynodup].
    + assert (Hyseen : In y seen) by (apply Hsub; exact Hydup).
      destruct (in_dec Z.eq_dec y seen) as [Hyseen' | Hynoseen].
      * apply IH with (seen := seen) (dups := dups); auto.
      * contradiction.
    + destruct (in_dec Z.eq_dec y seen) as [Hyseen | Hynoseen].
      * assert (Hsub' : forall v, In v (dups ++ [y]) -> In v seen).
        {
          intros v Hv.
          apply in_app_or in Hv as [Hv | Hv].
          - apply Hsub; exact Hv.
          - simpl in Hv. destruct Hv as [Hv | Hv]; [subst; exact Hyseen | contradiction].
        }
        apply IH with (seen := seen) (dups := dups ++ [y]); auto.
      * assert (Hsub' : forall v, In v dups -> In v (seen ++ [y])).
        {
          intros v Hv.
          apply in_or_app.
          left.
          apply Hsub; exact Hv.
        }
        apply IH with (seen := seen ++ [y]) (dups := dups); auto.
Qed.

Lemma duplicate_values_snoc_not_seen_not_dup :
  forall seen dups prefix x,
    (forall v, In v dups -> In v seen) ->
    ~ In x (seen_values_aux seen prefix) ->
    ~ In x (duplicate_values seen dups prefix) ->
    duplicate_values seen dups (prefix ++ [x]) =
    duplicate_values seen dups prefix.
Proof.
  intros seen dups prefix x Hsub Hseen Hdup.
  revert seen dups x Hsub Hseen Hdup.
  induction prefix as [| y ys IH]; intros seen dups x Hsub Hseen Hdup; simpl in *.
  - destruct (in_dec Z.eq_dec x dups) as [Hxdup | Hxdup].
    + contradiction.
    + destruct (in_dec Z.eq_dec x seen) as [Hxseen | Hxseen].
      * contradiction.
      * reflexivity.
  - destruct (in_dec Z.eq_dec y dups) as [Hydup | Hynodup].
    + assert (Hyseen : In y seen) by (apply Hsub; exact Hydup).
      destruct (in_dec Z.eq_dec y seen) as [Hyseen' | Hynoseen].
      * apply IH with (seen := seen) (dups := dups); auto.
      * contradiction.
    + destruct (in_dec Z.eq_dec y seen) as [Hyseen | Hynoseen].
      * assert (Hsub' : forall v, In v (dups ++ [y]) -> In v seen).
        {
          intros v Hv.
          apply in_app_or in Hv as [Hv | Hv].
          - apply Hsub; exact Hv.
          - simpl in Hv. destruct Hv as [Hv | Hv]; [subst; exact Hyseen | contradiction].
        }
        apply IH with (seen := seen) (dups := dups ++ [y]); auto.
      * assert (Hsub' : forall v, In v dups -> In v (seen ++ [y])).
        {
          intros v Hv.
          apply in_or_app.
          left.
          apply Hsub; exact Hv.
        }
        apply IH with (seen := seen ++ [y]) (dups := dups); auto.
Qed.

Lemma duplicate_values_in_seen_aux :
  forall seen dups prefix x,
    (forall v, In v dups -> In v seen) ->
    In x (duplicate_values seen dups prefix) ->
    In x (seen_values_aux seen prefix).
Proof.
  intros seen dups prefix x Hsub Hin.
  revert seen dups x Hsub Hin.
  induction prefix as [| y ys IH]; intros seen dups x Hsub Hin; simpl in *.
  - apply Hsub. exact Hin.
  - destruct (in_dec Z.eq_dec y dups) as [Hydup | Hynodup].
    + assert (Hyseen : In y seen) by (apply Hsub; exact Hydup).
      destruct (in_dec Z.eq_dec y seen) as [Hyseen' | Hynoseen].
      * apply IH with (seen := seen) (dups := dups); auto.
      * contradiction.
    + destruct (in_dec Z.eq_dec y seen) as [Hyseen | Hynoseen].
      * apply IH with (seen := seen) (dups := dups ++ [y]); auto.
        {
          intros v Hv.
          apply in_app_or in Hv as [Hv | Hv].
          - apply Hsub. exact Hv.
          - simpl in Hv. destruct Hv as [Hv | Hv]; [subst; exact Hyseen | contradiction].
        }
      * apply IH with (seen := seen ++ [y]) (dups := dups); auto.
        {
          intros v Hv.
          apply in_or_app.
          left.
          apply Hsub. exact Hv.
        }
Qed.

Lemma duplicate_values_in_seen :
  forall prefix x,
    In x (duplicate_values [] [] prefix) ->
    In x (seen_values prefix).
Proof.
  intros prefix x Hin.
  exact (duplicate_values_in_seen_aux [] [] prefix x (fun v Hv => match Hv with end) Hin).
Qed.

Lemma filter_not_in_app :
  forall dups l1 l2,
    filter_not_in dups (l1 ++ l2) = filter_not_in dups l1 ++ filter_not_in dups l2.
Proof.
  induction l1 as [| x xs IH]; intros l2; simpl.
  - reflexivity.
  - destruct (in_dec Z.eq_dec x dups); simpl; rewrite IH; reflexivity.
Qed.

Definition appears_twice_list (x : Z) (l : list Z) : Prop :=
  exists pre mid suf, l = pre ++ x :: mid ++ x :: suf.

Lemma appears_twice_list_cons :
  forall x y l,
    appears_twice_list x l ->
    appears_twice_list x (y :: l).
Proof.
  intros x y l [pre [mid [suf Heq]]].
  subst l.
  exists (y :: pre), mid, suf.
  reflexivity.
Qed.

Lemma appears_twice_list_head_tail :
  forall x ys,
    In x ys ->
    appears_twice_list x (x :: ys).
Proof.
  intros x ys Hin.
  apply in_split in Hin as [mid [suf Heq]].
  subst ys.
  exists nil, mid, suf.
  reflexivity.
Qed.

Lemma Znth_value_In :
  forall (A : Type) (xs : list A) (i : Z) (d : A),
    0 <= i < Zlength xs ->
    In (Znth i xs d) xs.
Proof.
  intros A xs i d Hi.
  unfold Znth.
  apply nth_In.
  rewrite Zlength_correct in Hi.
  lia.
Qed.

Lemma nth_error_Znth_Z :
  forall xs i,
    0 <= i < Zlength xs ->
    nth_error xs (Z.to_nat i) = Some (Znth i xs 0).
Proof.
  intros xs i Hi.
  unfold Znth.
  apply nth_error_nth'.
  rewrite Zlength_correct in Hi.
  lia.
Qed.

Lemma nth_error_to_Znth_Z :
  forall xs n x,
    nth_error xs n = Some x ->
    Znth (Z.of_nat n) xs 0 = x.
Proof.
  intros xs n x Hnth.
  unfold Znth.
  rewrite Nat2Z.id.
  apply nth_error_nth with (x := x) (d := 0) in Hnth.
  exact Hnth.
Qed.

Lemma seen_values_snoc_preserve :
  forall prefix x y,
    In x (seen_values prefix) ->
    In x (seen_values (prefix ++ [y])).
Proof.
  intros prefix x y Hx.
  destruct (in_dec Z.eq_dec y (seen_values prefix)) as [Hy | Hn].
  - rewrite seen_values_snoc_in by exact Hy.
    exact Hx.
  - rewrite seen_values_snoc_notin by exact Hn.
    apply in_or_app.
    left.
    exact Hx.
Qed.

Lemma seen_values_member_monotone :
  forall prefix rest x,
    In x (seen_values prefix) ->
    In x (seen_values (prefix ++ rest)).
Proof.
  intros prefix rest x Hx.
  induction rest using rev_ind.
  - rewrite app_nil_r.
    exact Hx.
  - rewrite app_assoc.
    apply seen_values_snoc_preserve.
    exact IHrest.
Qed.

Lemma in_seen_values_aux :
  forall seen rest x,
    In x seen \/ In x rest ->
    In x (seen_values_aux seen rest).
Proof.
  intros seen rest x Hin.
  revert seen x Hin.
  induction rest as [| y ys IH]; intros seen x Hin; simpl in *.
  - destruct Hin as [Hin | Hin].
    + exact Hin.
    + contradiction.
  - destruct (in_dec Z.eq_dec y seen) as [Hyseen | Hynoseen].
    + apply IH.
      destruct Hin as [Hin | Hin].
      * left. exact Hin.
      * destruct Hin as [Heq | Hin].
        -- subst x. left. exact Hyseen.
        -- right. exact Hin.
    + apply IH.
      destruct Hin as [Hin | Hin].
      * left. apply in_or_app. left. exact Hin.
      * destruct Hin as [Heq | Hin].
        -- subst x. left. apply in_or_app. right. simpl. left. reflexivity.
        -- right. exact Hin.
Qed.

Lemma in_seen_values :
  forall l x,
    In x l ->
    In x (seen_values l).
Proof.
  intros l x Hin.
  unfold seen_values.
  apply in_seen_values_aux.
  right.
  exact Hin.
Qed.

Lemma duplicate_values_snoc_preserve :
  forall prefix x y,
    In x (duplicate_values [] [] prefix) ->
    In x (duplicate_values [] [] (prefix ++ [y])).
Proof.
  intros prefix x y Hdup.
  destruct (in_dec Z.eq_dec y (duplicate_values [] [] prefix)) as [Hydup | Hnotdup].
  - rewrite duplicate_values_snoc_dup by exact Hydup.
    exact Hdup.
  - destruct (in_dec Z.eq_dec y (seen_values prefix)) as [Hyseen | Hnotseen].
    + rewrite duplicate_values_snoc_seen_not_dup;
        [| intros v Hv; contradiction | exact Hyseen | exact Hnotdup].
      apply in_or_app.
      left.
      exact Hdup.
    + rewrite duplicate_values_snoc_not_seen_not_dup;
        [| intros v Hv; contradiction | exact Hnotseen | exact Hnotdup].
      exact Hdup.
Qed.

Lemma duplicate_values_member_monotone :
  forall prefix rest x,
    In x (duplicate_values [] [] prefix) ->
    In x (duplicate_values [] [] (prefix ++ rest)).
Proof.
  intros prefix rest x Hdup.
  induction rest using rev_ind.
  - rewrite app_nil_r.
    exact Hdup.
  - rewrite app_assoc.
    apply duplicate_values_snoc_preserve.
    exact IHrest.
Qed.

Lemma seen_later_duplicate :
  forall prefix rest x,
    In x (seen_values prefix) ->
    In x rest ->
    In x (duplicate_values [] [] (prefix ++ rest)).
Proof.
  intros prefix rest x Hseen Hinrest.
  apply in_split in Hinrest as [mid [suf Heq]].
  subst rest.
  assert (Hseen' : In x (seen_values (prefix ++ mid))).
  {
    eapply seen_values_member_monotone.
    exact Hseen.
  }
  destruct (in_dec Z.eq_dec x (duplicate_values [] [] (prefix ++ mid))) as [Hdup | Hnotdup].
  - assert (Hdup1 : In x (duplicate_values [] [] ((prefix ++ mid) ++ [x]))).
    {
      apply duplicate_values_snoc_preserve with (y := x).
      exact Hdup.
    }
    replace (prefix ++ mid ++ x :: suf) with ((((prefix ++ mid) ++ [x]) ++ suf))
      by (rewrite app_assoc; rewrite <- app_assoc; simpl; reflexivity).
    eapply duplicate_values_member_monotone with (prefix := (prefix ++ mid) ++ [x]) (rest := suf).
    exact Hdup1.
  - assert (Hdup1 : In x (duplicate_values [] [] ((prefix ++ mid) ++ [x]))).
    {
      rewrite duplicate_values_snoc_seen_not_dup;
        [| intros v Hv; contradiction | exact Hseen' | exact Hnotdup].
      apply in_or_app.
      right.
      simpl.
      left.
      reflexivity.
    }
    replace (prefix ++ mid ++ x :: suf) with ((((prefix ++ mid) ++ [x]) ++ suf))
      by (rewrite app_assoc; rewrite <- app_assoc; simpl; reflexivity).
    eapply duplicate_values_member_monotone with (prefix := (prefix ++ mid) ++ [x]) (rest := suf).
    exact Hdup1.
Qed.

Lemma occurs_once_of_split_no_repeats :
  forall pre suf x,
    ~ In x pre ->
    ~ In x suf ->
    occurs_once_at (pre ++ x :: suf) x (Zlength pre).
Proof.
  intros pre suf x Hnopre Hnosuf.
  unfold occurs_once_at.
  split.
  - split.
    + rewrite Zlength_correct.
      lia.
    + rewrite Zlength_app, Zlength_cons.
      rewrite !Zlength_correct.
      simpl.
      lia.
  - split.
    + rewrite app_Znth2 by lia.
      replace (Zlength pre - Zlength pre) with 0 by lia.
      simpl.
      reflexivity.
	    + intros k Hk Hval.
	      destruct (Z.eq_dec k (Zlength pre)) as [Heq | Hneq].
	      * exact Heq.
	      * assert (Hcases : k < Zlength pre \/ k > Zlength pre) by lia.
	        destruct Hcases as [Hltpre | Hgtpre].
        -- exfalso.
           apply Hnopre.
           rewrite <- Hval.
           rewrite app_Znth1 by lia.
           apply Znth_value_In.
           lia.
	        -- exfalso.
	           apply Hnosuf.
	           rewrite <- Hval.
	           rewrite app_Znth2 by lia.
	           rewrite Znth_cons by lia.
	           apply Znth_value_In.
	           rewrite !Zlength_correct.
	           destruct Hk as [Hk0 Hk1].
	           rewrite Zlength_app, Zlength_cons in Hk1.
	           rewrite !Zlength_correct in Hk1.
	           rewrite Zlength_correct in Hgtpre.
	           simpl in Hk1.
	           lia.
Qed.

Lemma appears_twice_list_not_occurs_once :
  forall l x,
    appears_twice_list x l ->
    ~ occurs_once l x.
Proof.
  intros l x [pre [mid [suf Heq]]] [i Hocc].
  subst l.
  destruct Hocc as [Hi [Hval Huniq]].
  assert (Hk1 : 0 <= Zlength pre < Zlength (pre ++ x :: mid ++ x :: suf)).
  {
    split.
    - rewrite Zlength_correct.
      lia.
    - rewrite !Zlength_correct.
      repeat rewrite app_length.
      simpl.
      lia.
  }
  assert (Hk2 : 0 <= Zlength (pre ++ x :: mid) < Zlength (pre ++ x :: mid ++ x :: suf)).
  {
    split.
    - rewrite !Zlength_correct.
      repeat rewrite app_length.
      simpl.
      lia.
    - rewrite !Zlength_correct.
      repeat rewrite app_length.
      assert (Hmidlen : length (mid ++ x :: suf) = (length mid + S (length suf))%nat).
      {
        rewrite app_length.
        simpl.
        lia.
      }
      rewrite Hmidlen.
      simpl.
      lia.
  }
  assert (Hval1 : Znth (Zlength pre) (pre ++ x :: mid ++ x :: suf) 0 = x).
  {
    rewrite app_Znth2 by (rewrite !Zlength_app, !Zlength_cons; simpl; lia).
    replace (Zlength pre - Zlength pre) with 0 by lia.
    rewrite Znth_cons by lia.
    reflexivity.
  }
  assert (Hval2 : Znth (Zlength (pre ++ x :: mid)) (pre ++ x :: mid ++ x :: suf) 0 = x).
  {
    rewrite app_Znth2 by (rewrite !Zlength_app, !Zlength_cons; simpl; lia).
    replace (Zlength (pre ++ x :: mid) - Zlength (pre ++ x :: mid)) with 0 by lia.
    rewrite Znth_cons by lia.
    reflexivity.
  }
  pose proof (Huniq _ Hk1 Hval1) as Hi1.
  pose proof (Huniq _ Hk2 Hval2) as Hi2.
  rewrite Zlength_app, Zlength_cons in Hi2.
  simpl in Hi2.
  lia.
Qed.

Lemma duplicate_values_sound_aux :
  forall seen dups prefix x,
    (forall v, In v dups -> In v seen) ->
    In x (duplicate_values seen dups prefix) ->
    In x dups \/ (In x seen /\ In x prefix) \/ appears_twice_list x prefix.
Proof.
  intros seen dups prefix.
  induction prefix as [| y ys IH]; intros x Hsub Hin; simpl in *.
  - left.
    exact Hin.
  - destruct (in_dec Z.eq_dec y dups) as [Hydup | Hynodup].
    + destruct (IH x Hsub Hin) as [Hdup | [[Hseen Hpref] | Htwice]].
      * left.
        exact Hdup.
      * right.
        left.
        split; [exact Hseen | right; exact Hpref].
      * right.
        right.
        apply appears_twice_list_cons.
        exact Htwice.
    + destruct (in_dec Z.eq_dec y seen) as [Hyseen | Hynoseen].
      * assert (Hsub' : forall v, In v (dups ++ [y]) -> In v seen).
        {
          intros v Hv.
          apply in_app_or in Hv as [Hv | Hv].
          - apply Hsub.
            exact Hv.
          - simpl in Hv.
            destruct Hv as [Hv | Hv].
            + subst v.
              exact Hyseen.
            + contradiction.
        }
        destruct (IH x Hsub' Hin) as [Hdup | [[Hseen Hpref] | Htwice]].
        -- apply in_app_or in Hdup as [Hdup | Hdup].
           ++ left.
              exact Hdup.
           ++ simpl in Hdup.
              destruct Hdup as [Hdup | Hdup].
              ** subst x.
                 right.
                 left.
                 split; [exact Hyseen | left; reflexivity].
              ** contradiction.
        -- right.
           left.
           split; [exact Hseen | right; exact Hpref].
        -- right.
           right.
           apply appears_twice_list_cons.
           exact Htwice.
      * assert (Hsub' : forall v, In v dups -> In v (seen ++ [y])).
        {
          intros v Hv.
          apply in_or_app.
          left.
          apply Hsub.
          exact Hv.
        }
        destruct (IH x Hsub' Hin) as [Hdup | [[Hseen Hpref] | Htwice]].
        -- left.
           exact Hdup.
        -- apply in_app_or in Hseen as [Hseen | Hseen].
           ++ right.
              left.
              split; [exact Hseen | right; exact Hpref].
           ++ simpl in Hseen.
              destruct Hseen as [Hseen | Hseen].
              ** subst x.
                 right.
                 right.
                 apply appears_twice_list_head_tail.
                 exact Hpref.
              ** contradiction.
        -- right.
           right.
           apply appears_twice_list_cons.
           exact Htwice.
Qed.

Lemma duplicate_values_sound :
  forall prefix x,
    In x (duplicate_values [] [] prefix) ->
    appears_twice_list x prefix.
Proof.
  intros prefix x Hin.
  destruct (duplicate_values_sound_aux [] [] prefix x (fun v Hv => match Hv with end) Hin)
    as [Hdup | [[Hseen Hpref] | Htwice]].
  - contradiction.
  - contradiction.
  - exact Htwice.
Qed.

Lemma filter_not_in_In :
  forall dups l x,
    In x (filter_not_in dups l) <-> In x l /\ ~ In x dups.
Proof.
  intros dups l x.
  induction l as [| y ys IH]; simpl.
  - split.
    + intros Hin.
      contradiction.
    + intros [Hin _].
      contradiction.
  - destruct (in_dec Z.eq_dec y dups) as [Hydup | Hynodup].
    + split.
      * intros Hin.
        apply IH in Hin.
        destruct Hin as [Hin Hnot].
        split; [right; exact Hin | exact Hnot].
      * intros [[Heq | Hin] Hnot].
        { subst x. contradiction. }
        apply IH.
        split; assumption.
    + split.
      * intros Hin.
        destruct Hin as [Heq | Hin].
        { subst x. split; [left; reflexivity | exact Hynodup]. }
        apply IH in Hin.
        destruct Hin as [Hin Hnot].
        split; [right; exact Hin | exact Hnot].
      * intros [[Heq | Hin] Hnot].
        { subst x. left. reflexivity. }
        right.
        apply IH.
        split; assumption.
Qed.

Lemma not_in_duplicates_occurs_once :
  forall input x,
    In x input ->
    ~ In x (duplicate_values [] [] input) ->
    occurs_once input x.
Proof.
  intros input x Hin Hnodup.
  apply in_split in Hin as [pre [suf Heq]].
  subst input.
  assert (Hnopre : ~ In x pre).
  {
    intro Hinpre.
    apply Hnodup.
    eapply seen_later_duplicate with (prefix := pre) (rest := x :: suf).
    - apply in_seen_values.
      exact Hinpre.
    - simpl.
      left.
      reflexivity.
  }
  assert (Hnosuf : ~ In x suf).
  {
    intro Hinsuf.
    apply Hnodup.
    eapply seen_later_duplicate with (prefix := pre ++ [x]) (rest := suf).
    - apply in_seen_values.
      apply in_or_app.
      right.
      simpl.
      left.
      reflexivity.
    - exact Hinsuf.
  }
  exists (Zlength pre).
  apply occurs_once_of_split_no_repeats; assumption.
Qed.

Lemma occurs_once_implies_not_in_duplicates :
  forall input x i,
    occurs_once_at input x i ->
    ~ In x (duplicate_values [] [] input).
Proof.
  intros input x i Honce Hdup.
  pose proof (duplicate_values_sound input x Hdup) as Htwice.
  pose proof (appears_twice_list_not_occurs_once input x Htwice) as Hnotonce.
  apply Hnotonce.
  exists i.
  exact Honce.
Qed.

Lemma nth_error_filter_not_in_position :
  forall dups input j x,
    nth_error (filter_not_in dups input) j = Some x ->
    exists i, nth_error input i = Some x.
Proof.
  intros dups input.
  induction input as [| y ys IH]; intros j x Hnth; simpl in *.
  - destruct j; inversion Hnth.
  - destruct (in_dec Z.eq_dec y dups) as [Hydup | Hynodup].
    + destruct (IH j x Hnth) as [i Hi].
      exists (S i).
      exact Hi.
    + destruct j as [| j'].
      * inversion Hnth.
        subst x.
        exists 0%nat.
        reflexivity.
      * destruct (IH j' x Hnth) as [i Hi].
        exists (S i).
        exact Hi.
Qed.

Lemma nth_error_filter_not_in_order :
  forall dups input j1 j2 x1 x2,
    nth_error (filter_not_in dups input) j1 = Some x1 ->
    nth_error (filter_not_in dups input) j2 = Some x2 ->
    (j1 < j2)%nat ->
    exists i1 i2,
      nth_error input i1 = Some x1 /\
      nth_error input i2 = Some x2 /\
      (i1 < i2)%nat.
Proof.
  intros dups input.
  induction input as [| y ys IH]; intros j1 j2 x1 x2 Hnth1 Hnth2 Hlt; simpl in *.
  - destruct j1; inversion Hnth1.
  - destruct (in_dec Z.eq_dec y dups) as [Hydup | Hynodup].
    + destruct (IH j1 j2 x1 x2 Hnth1 Hnth2 Hlt) as [i1 [i2 [Hi1 [Hi2 Hlti]]]].
      exists (S i1), (S i2).
      repeat split; try exact Hi1; try exact Hi2; lia.
    + destruct j1 as [| j1']; destruct j2 as [| j2']; simpl in *; try lia.
      * inversion Hnth1.
        subst x1.
        destruct (nth_error_filter_not_in_position dups ys j2' x2 Hnth2) as [i2 Hi2].
        exists 0%nat, (S i2).
        repeat split; try reflexivity; try exact Hi2; lia.
      * destruct (IH j1' j2' x1 x2 Hnth1 Hnth2 Hlt) as [i1 [i2 [Hi1 [Hi2 Hlti]]]].
        exists (S i1), (S i2).
        repeat split; try exact Hi1; try exact Hi2; lia.
Qed.

Lemma filter_not_in_order_z :
  forall dups input j1 j2,
    0 <= j1 < j2 ->
    j2 < Zlength (filter_not_in dups input) ->
    exists i1 i2,
      0 <= i1 < i2 /\
      i2 < Zlength input /\
      Znth i1 input 0 = Znth j1 (filter_not_in dups input) 0 /\
      Znth i2 input 0 = Znth j2 (filter_not_in dups input) 0.
Proof.
  intros dups input j1 j2 Hj Hlen.
  assert (Hj1 : 0 <= j1 < Zlength (filter_not_in dups input)) by lia.
  pose proof (nth_error_Znth_Z (filter_not_in dups input) j1 Hj1) as Hnth1.
  pose proof (nth_error_Znth_Z (filter_not_in dups input) j2 (conj (ltac:(lia)) Hlen)) as Hnth2.
  assert (Hltnat : (Z.to_nat j1 < Z.to_nat j2)%nat).
  {
    apply Z2Nat.inj_lt.
    lia.
  }
  destruct (nth_error_filter_not_in_order dups input
              (Z.to_nat j1) (Z.to_nat j2)
              (Znth j1 (filter_not_in dups input) 0)
              (Znth j2 (filter_not_in dups input) 0)
              Hnth1 Hnth2 Hltnat)
    as [i1 [i2 [Hi1 [Hi2 Hlti]]]].
  exists (Z.of_nat i1), (Z.of_nat i2).
  split.
  - lia.
  - assert (Hi2len : (i2 < length input)%nat).
    {
      apply nth_error_Some.
      rewrite Hi2.
      discriminate.
    }
    split.
    + rewrite Zlength_correct.
      lia.
    + split.
      * apply nth_error_to_Znth_Z.
        exact Hi1.
      * apply nth_error_to_Znth_Z.
        exact Hi2.
Qed.

Lemma problem_26_spec_filter_not_in_duplicates :
  forall input,
    problem_26_spec input (filter_not_in (duplicate_values [] [] input) input).
Proof.
  intros input.
  unfold problem_26_spec.
  repeat split.
  - intros j Hj.
    apply not_in_duplicates_occurs_once.
    + apply (proj1 (filter_not_in_In (duplicate_values [] [] input) input (Znth j (filter_not_in (duplicate_values [] [] input) input) 0))).
      apply Znth_value_In.
      exact Hj.
    + intro Hdup.
      apply (proj1 (filter_not_in_In (duplicate_values [] [] input) input (Znth j (filter_not_in (duplicate_values [] [] input) input) 0))) in
        (Znth_value_In Z (filter_not_in (duplicate_values [] [] input) input) j 0 Hj).
      destruct (filter_not_in_In (duplicate_values [] [] input) input
                  (Znth j (filter_not_in (duplicate_values [] [] input) input) 0)) as [_ Hback].
      pose proof (Znth_value_In Z (filter_not_in (duplicate_values [] [] input) input) j 0 Hj) as Hinout.
      apply filter_not_in_In in Hinout.
      exact (proj2 Hinout Hdup).
  - intros i Hi Honce.
    apply (proj2 (filter_not_in_In (duplicate_values [] [] input) input (Znth i input 0))).
    split.
    + rewrite <- (proj1 Honce).
      apply Znth_value_In.
      exact Hi.
    + eapply occurs_once_implies_not_in_duplicates.
      exact Honce.
  - intros j1 j2 Hj12 Hj2.
    eapply filter_not_in_order_z.
    + exact Hj12.
    + exact Hj2.
Qed.
