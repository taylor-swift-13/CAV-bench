Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260704_20374717354_p069_search Require Import p069_search_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p069_search.

Local Open Scope Z_scope.
Local Open Scope list.

Lemma seen_values_aux_69_Zlength_bound :
  forall seen rest,
    Zlength (seen_values_aux_69 seen rest) <= Zlength seen + Zlength rest.
Proof.
  intros seen rest.
  revert seen.
  induction rest as [| x xs IH]; intros seen; simpl.
  - rewrite Zlength_nil. lia.
  - destruct (in_dec Z.eq_dec x seen).
    + specialize (IH seen).
      rewrite Zlength_cons. lia.
    + specialize (IH (seen ++ x :: nil)).
      rewrite Zlength_app, Zlength_cons, Zlength_nil in IH.
      rewrite Zlength_cons. lia.
Qed.

Lemma seen_values_aux_69_complete :
  forall seen rest x,
    In x seen \/ In x rest -> In x (seen_values_aux_69 seen rest).
Proof.
  intros seen rest.
  revert seen.
  induction rest as [| y ys IH]; intros seen x Hin.
  - simpl. tauto.
  - simpl.
    destruct Hin as [Hin | [Heq | Hin]].
    + destruct (in_dec Z.eq_dec y seen).
      * apply IH. now left.
      * apply IH. left. apply in_or_app. left. exact Hin.
    + subst y.
      destruct (in_dec Z.eq_dec x seen).
      * apply IH. now left.
      * apply IH. left. apply in_or_app. right. simpl. auto.
    + destruct (in_dec Z.eq_dec y seen).
      * apply IH. now right.
      * apply IH. right. exact Hin.
Qed.

Lemma seen_values_aux_69_sound :
  forall seen rest x,
    In x (seen_values_aux_69 seen rest) -> In x seen \/ In x rest.
Proof.
  intros seen rest.
  revert seen.
  induction rest as [| y ys IH]; intros seen x Hin.
  - simpl in Hin. now left.
  - simpl in Hin.
    destruct (in_dec Z.eq_dec y seen).
    + apply IH in Hin.
      destruct Hin as [Hin | Hin].
      * now left.
      * right. now right.
    + apply IH in Hin.
      destruct Hin as [Hin | Hin].
      * apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        -- now left.
        -- simpl in Hin. destruct Hin as [Hx | Hnil].
           ++ subst x. right. now left.
           ++ contradiction.
      * right. now right.
Qed.

Lemma seen_values_69_complete :
  forall l x,
    In x l -> In x (seen_values_69 l).
Proof.
  intros l x Hin.
  unfold seen_values_69.
  apply seen_values_aux_69_complete.
  right. exact Hin.
Qed.

Lemma seen_values_69_sound :
  forall l x,
    In x (seen_values_69 l) -> In x l.
Proof.
  intros l x Hin.
  unfold seen_values_69 in Hin.
  pose proof (seen_values_aux_69_sound nil l x Hin) as Hsound.
  destruct Hsound as [Hnil | Hl].
  - inversion Hnil.
  - exact Hl.
Qed.

Lemma seen_values_69_iff :
  forall l x,
    In x (seen_values_69 l) <-> In x l.
Proof.
  intros l x.
  split.
  - apply seen_values_69_sound.
  - apply seen_values_69_complete.
Qed.

Lemma seen_values_aux_69_nodup :
  forall seen rest,
    NoDup seen ->
    NoDup (seen_values_aux_69 seen rest).
Proof.
  intros seen rest Hnodup.
  revert seen Hnodup.
  induction rest as [| x xs IH]; intros seen Hnodup; simpl.
  - exact Hnodup.
  - destruct (in_dec Z.eq_dec x seen).
    + apply IH. exact Hnodup.
    + apply IH.
      apply NoDup_app.
      * exact Hnodup.
      * constructor; [intro Hcontra; inversion Hcontra | constructor].
      * intros a Ha. simpl. intros [Heq | Hfalse].
        -- subst a. contradiction.
        -- contradiction.
Qed.

Lemma seen_values_69_nodup :
  forall l,
    NoDup (seen_values_69 l).
Proof.
  intro l.
  unfold seen_values_69.
  apply seen_values_aux_69_nodup.
  constructor.
Qed.

Lemma has_first_69_full_spec :
  forall vals x,
    has_first_69 (Z.to_nat (Zlength vals)) x vals = true <-> In x vals.
Proof.
  induction vals as [| v vs IH]; intros x.
  - simpl. split; [discriminate | tauto].
  - rewrite Zlength_cons.
    rewrite (Z2Nat.inj_succ (Zlength vs)) by apply Zlength_nonneg.
    simpl.
    destruct (Z.eqb_spec x v).
    + subst v.
      split.
      * intros _. left. reflexivity.
      * intros _. reflexivity.
    + rewrite IH.
      split.
      * intro H. right. exact H.
      * intros [Hfalse | Hin].
        -- subst. contradiction.
        -- exact Hin.
Qed.

Lemma count_not_in_69_zero :
  forall x l,
    ~ In x l ->
    zcount_69 x l = 0.
Proof.
  intros x l Hnotin.
  unfold zcount_69.
  assert (Hcount_zero : count x l = 0%nat).
  {
    induction l as [| y ys IH].
    - reflexivity.
    - simpl in Hnotin.
      simpl.
      destruct (Z.eqb x y) eqn:Heq.
      + apply Z.eqb_eq in Heq. subst y.
        exfalso. apply Hnotin. left. reflexivity.
      + apply IH. tauto.
  }
  rewrite Hcount_zero.
  reflexivity.
Qed.

Lemma zcount_69_bound :
  forall x l,
    0 <= zcount_69 x l <= Zlength l.
Proof.
  intros x l.
  unfold zcount_69.
  split.
  - apply Nat2Z.is_nonneg.
  - rewrite Zlength_correct.
    apply Nat2Z.inj_le.
    induction l as [| y ys IH].
    + simpl. lia.
    + simpl. destruct (Z.eqb x y); lia.
Qed.

Lemma count_app_last :
  forall x l y,
    count x (l ++ y :: nil) =
    if Z.eq_dec x y then S (count x l) else count x l.
Proof.
  intros x l.
  induction l as [| h t IH]; intros y; simpl.
  - destruct (Z.eq_dec x y) as [Heq | Hneq].
    + subst y. rewrite Z.eqb_refl. reflexivity.
    + destruct (Z.eqb x y) eqn:Heqb.
      * apply Z.eqb_eq in Heqb. contradiction.
      * reflexivity.
  - destruct (Z.eqb x h) eqn:Heqh.
    + rewrite IH.
      destruct (Z.eq_dec x y); lia.
    + apply IH.
Qed.

Lemma zcount_app_last :
  forall x l y,
    zcount_69 x (l ++ y :: nil) =
    if Z.eq_dec x y then zcount_69 x l + 1 else zcount_69 x l.
Proof.
  intros x l y.
  unfold zcount_69.
  rewrite count_app_last.
  destruct (Z.eq_dec x y).
  - subst y. lia.
  - reflexivity.
Qed.

Lemma Znth_map :
  forall {A B} (f : A -> B) l i da db,
    0 <= i < Zlength l ->
    Znth i (map f l) db = f (Znth i l da).
Proof.
  intros A B f l i da db Hi.
  unfold Znth.
  apply map_nth_len.
  rewrite Zlength_correct in Hi.
  lia.
Qed.

Lemma seen_values_aux_69_append_last :
  forall seen rest x,
    seen_values_aux_69 seen (rest ++ x :: nil) =
    let seen' := seen_values_aux_69 seen rest in
    if in_dec Z.eq_dec x seen' then seen' else seen' ++ x :: nil.
Proof.
  intros seen rest.
  revert seen.
  induction rest as [| y ys IH]; intros seen x; simpl.
  - reflexivity.
  - destruct (in_dec Z.eq_dec y seen).
    + apply IH.
    + rewrite IH.
      reflexivity.
Qed.

Lemma seen_values_69_append_last_in :
  forall l x,
    In x (seen_values_69 l) ->
    seen_values_69 (l ++ x :: nil) = seen_values_69 l.
Proof.
  intros l x Hin.
  unfold seen_values_69.
  remember (seen_values_aux_69 nil l) as seen' eqn:Hseen.
  rewrite (seen_values_aux_69_append_last nil l x).
  rewrite <- Hseen.
  simpl.
  destruct (in_dec Z.eq_dec x seen').
  - reflexivity.
  - exfalso. apply n. subst seen'. exact Hin.
Qed.

Lemma seen_values_69_append_last_notin :
  forall l x,
    ~ In x (seen_values_69 l) ->
    seen_values_69 (l ++ x :: nil) = seen_values_69 l ++ x :: nil.
Proof.
  intros l x Hnotin.
  unfold seen_values_69.
  remember (seen_values_aux_69 nil l) as seen' eqn:Hseen.
  rewrite (seen_values_aux_69_append_last nil l x).
  rewrite <- Hseen.
  simpl.
  destruct (in_dec Z.eq_dec x seen').
  - exfalso. apply Hnotin. subst seen'. exact i.
  - reflexivity.
Qed.

Lemma has_first_69_succ_miss :
  forall j vals x,
    0 <= j < Zlength vals ->
    x <> Znth j vals 0 ->
    has_first_69 (Z.to_nat (j + 1)) x vals = has_first_69 (Z.to_nat j) x vals.
Proof.
  intros j vals.
  revert j.
  induction vals as [| v vs IH]; intros j x Hj Hneq.
  - rewrite Zlength_nil in Hj. lia.
  - rewrite Zlength_cons in Hj.
    destruct (Z.eq_dec j 0).
    + subst j. simpl in Hneq.
      destruct (Z.eq_dec x v).
      * contradiction.
      * simpl. rewrite Z.eqb_neq by assumption. reflexivity.
    + assert (0 < j) by lia.
      assert (Hj' : 0 <= j - 1 < Zlength vs) by lia.
      specialize (IH (j - 1) x Hj').
      simpl.
      destruct (Z.eqb x v) eqn:Heq.
      * reflexivity.
      * rewrite <- IH.
        -- reflexivity.
        -- replace (Znth (j - 1) vs 0) with (Znth j (v :: vs) 0) by (unfold Znth; lia).
           exact Hneq.
Qed.

Lemma update_first_count_69_succ_miss :
  forall j vals cnts x,
    Zlength vals = Zlength cnts ->
    0 <= j < Zlength vals ->
    x <> Znth j vals 0 ->
    update_first_count_69 (Z.to_nat (j + 1)) x vals cnts =
    update_first_count_69 (Z.to_nat j) x vals cnts.
Proof.
  intros j vals.
  revert j.
  induction vals as [| v vs IH]; intros j cnts x Hlen Hj Hneq.
  - rewrite Zlength_nil in Hlen. apply Zlength_nil_inv in Hlen. subst cnts.
    rewrite Zlength_nil in Hj. lia.
  - destruct cnts as [| c cs].
    { simpl in Hlen. discriminate. }
    rewrite !Zlength_cons in Hlen.
    destruct (Z.eq_dec j 0).
    + subst j. simpl in Hneq.
      destruct (Z.eq_dec x v).
      * contradiction.
      * simpl. rewrite Z.eqb_neq by assumption. reflexivity.
    + assert (0 < j) by lia.
      assert (Hj' : 0 <= j - 1 < Zlength vs) by lia.
      simpl.
      destruct (Z.eqb x v) eqn:Heq.
      * reflexivity.
      * apply IH.
        -- lia.
        -- exact Hj'.
        -- replace (Znth (j - 1) vs 0) with (Znth j (v :: vs) 0) by (unfold Znth; lia).
           exact Hneq.
Qed.

Lemma has_first_69_before_hit_false :
  forall j vals,
    NoDup vals ->
    0 <= j < Zlength vals ->
    has_first_69 (Z.to_nat j) (Znth j vals 0) vals = false.
Proof.
  intros j vals.
  revert j.
  induction vals as [| v vs IH]; intros j Hnodup Hj.
  - rewrite Zlength_nil in Hj. lia.
  - inversion Hnodup as [| ? ? Hnotin Hnodup']; subst.
    rewrite Zlength_cons in Hj.
    destruct (Z.eq_dec j 0).
    + subst j. simpl. reflexivity.
    + assert (0 < j) by lia.
      assert (Hj' : 0 <= j - 1 < Zlength vs) by lia.
      simpl.
      assert (HZnth : Znth j (v :: vs) 0 = Znth (j - 1) vs 0) by (unfold Znth; lia).
      rewrite HZnth.
      destruct (Z.eq_dec (Znth (j - 1) vs 0) v).
      * subst v.
        exfalso.
        apply Hnotin.
        unfold Znth in e.
        rewrite <- e.
        apply nth_In.
        rewrite Zlength_correct in Hj'.
        lia.
      * rewrite Z.eqb_neq by assumption.
        apply IH; assumption.
Qed.

Lemma update_first_count_69_before_hit :
  forall j vals cnts,
    NoDup vals ->
    Zlength vals = Zlength cnts ->
    0 <= j < Zlength vals ->
    update_first_count_69 (Z.to_nat j) (Znth j vals 0) vals cnts = cnts.
Proof.
  intros j vals.
  revert j.
  induction vals as [| v vs IH]; intros j cnts Hnodup Hlen Hj.
  - rewrite Zlength_nil in Hj. lia.
  - destruct cnts as [| c cs].
    { simpl in Hlen. discriminate. }
    inversion Hnodup as [| ? ? Hnotin Hnodup']; subst.
    rewrite !Zlength_cons in Hlen.
    destruct (Z.eq_dec j 0).
    + subst j. simpl. reflexivity.
    + assert (0 < j) by lia.
      assert (Hj' : 0 <= j - 1 < Zlength vs) by lia.
      simpl.
      assert (HZnth : Znth j (v :: vs) 0 = Znth (j - 1) vs 0) by (unfold Znth; lia).
      rewrite HZnth.
      assert (Hneq : Znth (j - 1) vs 0 <> v).
      {
        intro Heq.
        apply Hnotin.
        subst v.
        apply nth_In.
        rewrite Zlength_correct in Hj'.
        unfold Znth in Heq.
        lia.
      }
      rewrite Z.eqb_neq by exact Hneq.
      f_equal.
      apply IH; try assumption; lia.
Qed.
