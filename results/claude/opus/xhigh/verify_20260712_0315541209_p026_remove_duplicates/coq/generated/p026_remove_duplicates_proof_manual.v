Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260712_0315541209_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p026_remove_duplicates.
Import ListNotations.
Local Open Scope sac.

(* ============================================================= *)
(* ==================  HELPER LEMMAS  ========================== *)
(* ============================================================= *)
(* ===== Bridges between In and Znth ===== *)

Lemma Znth_In_Z : forall (l: list Z) (i: Z),
  0 <= i < Zlength l -> In (Znth i l 0) l.
Proof.
  intros. unfold Znth. apply nth_In.
  rewrite Zlength_correct in H. lia.
Qed.

Lemma In_Znth_Z : forall (l: list Z) (x: Z),
  In x l -> exists i, 0 <= i < Zlength l /\ Znth i l 0 = x.
Proof.
  intros. apply (In_nth l x 0) in H. destruct H as [n [Hn Hx]].
  exists (Z.of_nat n). split.
  - rewrite Zlength_correct. lia.
  - unfold Znth. rewrite Nat2Z.id. auto.
Qed.

(* ===== cons unfolding equations ===== *)

Lemma seen_values_aux_cons : forall a l s,
  seen_values_aux s (a :: l)
  = if in_dec Z.eq_dec a s then seen_values_aux s l else seen_values_aux (s ++ [a]) l.
Proof. reflexivity. Qed.

Lemma duplicate_values_cons : forall a l s d,
  duplicate_values s d (a :: l)
  = if in_dec Z.eq_dec a d then duplicate_values s d l
    else if in_dec Z.eq_dec a s then duplicate_values s (d ++ [a]) l
    else duplicate_values (s ++ [a]) d l.
Proof. reflexivity. Qed.

Lemma filter_not_in_cons : forall a l d,
  filter_not_in d (a :: l)
  = if in_dec Z.eq_dec a d then filter_not_in d l else a :: filter_not_in d l.
Proof. reflexivity. Qed.

(* ===== seen_values membership ===== *)

Lemma seen_values_aux_In : forall (l s: list Z) (x: Z),
  In x (seen_values_aux s l) <-> In x s \/ In x l.
Proof.
  induction l as [| a l IH]; intros s x.
  - simpl. tauto.
  - rewrite seen_values_aux_cons. simpl (In x (a :: l)).
    destruct (in_dec Z.eq_dec a s) as [Ha | Ha].
    + rewrite IH. split.
      * tauto.
      * intros [H | [H | H]]; try tauto. left. rewrite <- H. exact Ha.
    + rewrite IH. rewrite in_app_iff. simpl (In x (a :: nil)). tauto.
Qed.

Lemma seen_In : forall (l: list Z) (x: Z),
  In x (seen_values l) <-> In x l.
Proof.
  intros. unfold seen_values. rewrite seen_values_aux_In. simpl. tauto.
Qed.

(* ===== seen_values_aux is a left fold: app law ===== *)

Lemma seen_values_aux_app : forall (l1 l2 s: list Z),
  seen_values_aux s (l1 ++ l2) = seen_values_aux (seen_values_aux s l1) l2.
Proof.
  induction l1 as [| a l1 IH]; intros l2 s.
  - reflexivity.
  - simpl (( a :: l1) ++ l2). rewrite !seen_values_aux_cons.
    destruct (in_dec Z.eq_dec a s); rewrite IH; reflexivity.
Qed.

(* ===== paired duplicate-tracking fold ===== *)

Fixpoint dv_pair (seen dup rest : list Z) : list Z * list Z :=
  match rest with
  | [] => (seen, dup)
  | x :: xs =>
      if in_dec Z.eq_dec x dup then dv_pair seen dup xs
      else if in_dec Z.eq_dec x seen then dv_pair seen (dup ++ [x]) xs
      else dv_pair (seen ++ [x]) dup xs
  end.

Lemma dv_pair_cons : forall a l s d,
  dv_pair s d (a :: l)
  = if in_dec Z.eq_dec a d then dv_pair s d l
    else if in_dec Z.eq_dec a s then dv_pair s (d ++ [a]) l
    else dv_pair (s ++ [a]) d l.
Proof. reflexivity. Qed.

Lemma dv_pair_snd : forall (l s d: list Z),
  snd (dv_pair s d l) = duplicate_values s d l.
Proof.
  induction l as [| a l IH]; intros s d.
  - reflexivity.
  - rewrite dv_pair_cons, duplicate_values_cons.
    destruct (in_dec Z.eq_dec a d); [ apply IH |].
    destruct (in_dec Z.eq_dec a s); apply IH.
Qed.

Lemma dv_pair_app : forall (l1 l2 s d: list Z),
  dv_pair s d (l1 ++ l2)
  = dv_pair (fst (dv_pair s d l1)) (snd (dv_pair s d l1)) l2.
Proof.
  induction l1 as [| a l1 IH]; intros l2 s d.
  - reflexivity.
  - change ((a :: l1) ++ l2) with (a :: (l1 ++ l2)).
    rewrite !dv_pair_cons.
    destruct (in_dec Z.eq_dec a d).
    + apply IH.
    + destruct (in_dec Z.eq_dec a s); apply IH.
Qed.

Lemma dv_pair_fst_seen : forall (l s d: list Z),
  incl d s ->
  fst (dv_pair s d l) = seen_values_aux s l.
Proof.
  induction l as [| a l IH]; intros s d Hincl.
  - reflexivity.
  - rewrite dv_pair_cons, seen_values_aux_cons.
    destruct (in_dec Z.eq_dec a d) as [Had | Had].
    + (* a in d, so a in s *)
      assert (In a s) as Has by (apply Hincl; auto).
      destruct (in_dec Z.eq_dec a s) as [Has' | Has']; [| contradiction].
      apply IH; auto.
    + destruct (in_dec Z.eq_dec a s) as [Has | Has].
      * apply IH. intros y Hy. apply in_app_iff in Hy.
        destruct Hy as [Hy | [Hy | []]]; [ apply Hincl; auto | subst; auto ].
      * apply IH. intros y Hy. apply in_app_iff. left. apply Hincl; auto.
Qed.

(* ===== snoc laws for seen_values / duplicate_values ===== *)

Lemma seen_values_snoc : forall (l: list Z) (c: Z),
  seen_values (l ++ [c])
  = if in_dec Z.eq_dec c (seen_values l) then seen_values l else seen_values l ++ [c].
Proof.
  intros. unfold seen_values. rewrite seen_values_aux_app.
  rewrite seen_values_aux_cons.
  destruct (in_dec Z.eq_dec c (seen_values_aux [] l)); reflexivity.
Qed.

Lemma duplicate_values_snoc : forall (l: list Z) (c: Z),
  duplicate_values [] [] (l ++ [c])
  = if in_dec Z.eq_dec c (duplicate_values [] [] l) then duplicate_values [] [] l
    else if in_dec Z.eq_dec c (seen_values l) then duplicate_values [] [] l ++ [c]
    else duplicate_values [] [] l.
Proof.
  intros.
  assert (Hincl : incl (@nil Z) (@nil Z)) by (intros y []).
  rewrite <- (dv_pair_snd (l ++ [c]) [] []).
  rewrite dv_pair_app.
  rewrite (dv_pair_fst_seen l [] [] Hincl).
  rewrite (dv_pair_snd l [] []).
  change (seen_values_aux [] l) with (seen_values l).
  rewrite dv_pair_cons.
  destruct (in_dec Z.eq_dec c (duplicate_values [] [] l)) as [H1 | H1].
  - reflexivity.
  - destruct (in_dec Z.eq_dec c (seen_values l)) as [H2 | H2]; reflexivity.
Qed.

(* ===== two_idx: value appears at two distinct indices ===== *)

Definition two_idx (l: list Z) (x: Z) : Prop :=
  exists i j, 0 <= i < Zlength l /\ 0 <= j < Zlength l /\ i <> j /\
              Znth i l 0 = x /\ Znth j l 0 = x.

Lemma Znth_snoc_last : forall (l: list Z) (c: Z),
  Znth (Zlength l) (l ++ [c]) 0 = c.
Proof.
  intros. rewrite app_Znth2 by lia.
  replace (Zlength l - Zlength l) with 0 by lia.
  apply Znth0_cons.
Qed.

Lemma two_idx_snoc : forall (l: list Z) (c x: Z),
  two_idx (l ++ [c]) x <-> two_idx l x \/ (x = c /\ In x l).
Proof.
  intros l c x. unfold two_idx. split.
  - intros [i [j [Hi [Hj [Hij [Hix Hjx]]]]]].
    rewrite Zlength_app_cons in Hi, Hj.
    destruct (Z.eq_dec i (Zlength l)) as [Hi_last | Hi_last].
    + (* i is last; then j < Zlength l *)
      assert (Hj_lt : 0 <= j < Zlength l) by lia.
      right.
      rewrite Hi_last in Hix. rewrite Znth_snoc_last in Hix.
      rewrite app_Znth1 in Hjx by lia.
      split; [ congruence |].
      rewrite <- Hjx. apply Znth_In_Z; auto.
    + destruct (Z.eq_dec j (Zlength l)) as [Hj_last | Hj_last].
      * assert (Hi_lt : 0 <= i < Zlength l) by lia.
        right.
        rewrite Hj_last in Hjx. rewrite Znth_snoc_last in Hjx.
        rewrite app_Znth1 in Hix by lia.
        split; [ congruence |].
        rewrite <- Hix. apply Znth_In_Z; auto.
      * (* both < Zlength l *)
        assert (Hi_lt : 0 <= i < Zlength l) by lia.
        assert (Hj_lt : 0 <= j < Zlength l) by lia.
        left. exists i, j.
        rewrite app_Znth1 in Hix by lia.
        rewrite app_Znth1 in Hjx by lia.
        repeat split; try lia; auto.
  - intros [H | [Hxc HIn]].
    + destruct H as [i [j [Hi [Hj [Hij [Hix Hjx]]]]]].
      exists i, j.
      rewrite Zlength_app_cons.
      rewrite app_Znth1 by lia. rewrite app_Znth1 by lia.
      repeat split; try lia; auto.
    + apply In_Znth_Z in HIn. destruct HIn as [i [Hi Hix]].
      exists i, (Zlength l).
      rewrite Zlength_app_cons.
      pose proof (Zlength_nonneg l).
      rewrite app_Znth1 by lia. rewrite Znth_snoc_last.
      repeat split; try lia; try congruence.
Qed.

Lemma dup_iff_twoidx : forall (l: list Z) (x: Z),
  In x (duplicate_values [] [] l) <-> two_idx l x.
Proof.
  intros l; induction l as [| a l0 IHl] using rev_ind; intros x.
  - simpl. unfold two_idx. split.
    + intros [].
    + intros [i [j [Hi _]]]. rewrite Zlength_nil in Hi. lia.
  - rewrite duplicate_values_snoc. rewrite two_idx_snoc.
    destruct (in_dec Z.eq_dec a (duplicate_values [] [] l0)) as [Ha | Ha].
    + (* a is a duplicate in l0, i.e. two_idx l0 a *)
      rewrite IHl in Ha.
      rewrite IHl. split.
      * intros H. left; auto.
      * intros [H | [Hxa HIn]]; auto. rewrite Hxa. exact Ha.
    + rewrite IHl in Ha. (* ~ two_idx l0 a *)
      destruct (in_dec Z.eq_dec a (seen_values l0)) as [Hs | Hs].
      * rewrite seen_In in Hs. (* In a l0 *)
        rewrite in_app_iff. simpl (In x (a :: nil)). rewrite IHl. split.
        -- intros [H | [H | []]].
           ++ left; auto.
           ++ right. split; [ congruence | rewrite <- H; exact Hs ].
        -- intros [H | [Hxa HIn]].
           ++ left; auto.
           ++ right. left. congruence.
      * rewrite seen_In in Hs. (* ~ In a l0 *)
        rewrite IHl. split.
        -- intros H. left; auto.
        -- intros [H | [Hxa HIn]]; auto.
           rewrite Hxa in HIn. contradiction.
Qed.

(* ===== filter_not_in laws ===== *)

Lemma filter_not_in_snoc : forall (d l: list Z) (c: Z),
  filter_not_in d (l ++ [c])
  = filter_not_in d l ++ (if in_dec Z.eq_dec c d then [] else [c]).
Proof.
  intros d l c. induction l as [| a l IH].
  - simpl (nil ++ [c]). rewrite filter_not_in_cons.
    destruct (in_dec Z.eq_dec c d); simpl; reflexivity.
  - simpl ((a :: l) ++ [c]). rewrite !filter_not_in_cons.
    destruct (in_dec Z.eq_dec a d).
    + rewrite IH. reflexivity.
    + rewrite IH. reflexivity.
Qed.

Lemma filter_In_iff : forall (d l: list Z) (x: Z),
  In x (filter_not_in d l) <-> In x l /\ ~ In x d.
Proof.
  intros d l x. induction l as [| a l IH].
  - simpl. tauto.
  - rewrite filter_not_in_cons. destruct (in_dec Z.eq_dec a d) as [Ha | Ha].
    + rewrite IH. simpl. split.
      * intros [H1 H2]; auto.
      * intros [[H | H] H2]; auto. subst a; contradiction.
    + simpl. rewrite IH. split.
      * intros [H | [H1 H2]].
        -- subst a; auto.
        -- auto.
      * intros [[H | H1] H2].
        -- left; auto.
        -- right; auto.
Qed.

Lemma Zlength_filter_le : forall (d l: list Z),
  Zlength (filter_not_in d l) <= Zlength l.
Proof.
  intros d l. induction l as [| a l IH].
  - simpl. lia.
  - rewrite filter_not_in_cons. rewrite (Zlength_cons a l).
    destruct (in_dec Z.eq_dec a d).
    + lia.
    + rewrite Zlength_cons. lia.
Qed.

(* single-element source index inside filter_not_in *)
Lemma filter_elem_source : forall (d l: list Z) (j: Z),
  0 <= j < Zlength (filter_not_in d l) ->
  exists i, 0 <= i < Zlength l /\ Znth i l 0 = Znth j (filter_not_in d l) 0.
Proof.
  intros d l. induction l as [| a l IH]; intros j Hj.
  - simpl in Hj. rewrite Zlength_nil in Hj. lia.
  - rewrite filter_not_in_cons in Hj |- *.
    destruct (in_dec Z.eq_dec a d) as [Ha | Ha].
    + (* a filtered out: source shifts by 1 *)
      destruct (IH j Hj) as [i [Hi Hval]].
      exists (i + 1). split.
      * rewrite Zlength_cons. lia.
      * rewrite Znth_cons by lia. replace (i + 1 - 1) with i by lia. auto.
    + (* a kept, head *)
      destruct (Z.eq_dec j 0) as [Hj0 | Hj0].
      * exists 0. subst j. rewrite Zlength_cons.
        pose proof (Zlength_nonneg l).
        split; [ lia |].
        rewrite Znth0_cons. rewrite Znth0_cons. reflexivity.
      * assert (Hj' : 0 <= j - 1 < Zlength (filter_not_in d l)).
        { rewrite Zlength_cons in Hj. lia. }
        destruct (IH (j - 1) Hj') as [i [Hi Hval]].
        exists (i + 1). split.
        -- rewrite Zlength_cons. lia.
        -- rewrite Znth_cons by lia. replace (i + 1 - 1) with i by lia.
           rewrite Znth_cons by lia. auto.
Qed.

(* order preservation of filter_not_in *)
Lemma filter_order : forall (d l: list Z) (j1 j2: Z),
  0 <= j1 < j2 ->
  j2 < Zlength (filter_not_in d l) ->
  exists i1 i2, 0 <= i1 < i2 /\ i2 < Zlength l /\
    Znth i1 l 0 = Znth j1 (filter_not_in d l) 0 /\
    Znth i2 l 0 = Znth j2 (filter_not_in d l) 0.
Proof.
  intros d l. induction l as [| a l IH]; intros j1 j2 H12 Hj2.
  - simpl in Hj2. rewrite Zlength_nil in Hj2. lia.
  - rewrite filter_not_in_cons in Hj2 |- *.
    destruct (in_dec Z.eq_dec a d) as [Ha | Ha].
    + (* a dropped: shift everything by 1 *)
      destruct (IH j1 j2 H12 Hj2) as [i1 [i2 [Hi1 [Hi2 [Hv1 Hv2]]]]].
      exists (i1 + 1), (i2 + 1). rewrite Zlength_cons.
      repeat split; try lia.
      * rewrite Znth_cons by lia. replace (i1 + 1 - 1) with i1 by lia. auto.
      * rewrite Znth_cons by lia. replace (i2 + 1 - 1) with i2 by lia. auto.
    + (* a kept as head *)
      destruct (Z.eq_dec j1 0) as [Hj1 | Hj1].
      * (* j1 = 0 -> i1 = 0; j2 >= 1 -> use filter_elem_source on tail *)
        subst j1.
        assert (Hj2' : 0 <= j2 - 1 < Zlength (filter_not_in d l)).
        { rewrite Zlength_cons in Hj2. lia. }
        destruct (filter_elem_source d l (j2 - 1) Hj2') as [i2 [Hi2 Hv2]].
        exists 0, (i2 + 1). rewrite Zlength_cons.
        pose proof (Zlength_nonneg l).
        repeat split; try lia.
        rewrite Znth_cons by lia. replace (i2 + 1 - 1) with i2 by lia.
        rewrite Znth_cons by lia. auto.
      * (* j1 >= 1 : both in tail *)
        assert (Hj2' : 0 <= j2 - 1 < Zlength (filter_not_in d l)).
        { rewrite Zlength_cons in Hj2. lia. }
        assert (H12' : 0 <= j1 - 1 < j2 - 1) by lia.
        destruct (IH (j1 - 1) (j2 - 1) H12' (proj2 Hj2')) as [i1 [i2 [Hi1 [Hi2 [Hv1 Hv2]]]]].
        exists (i1 + 1), (i2 + 1). rewrite Zlength_cons.
        repeat split; try lia.
        -- rewrite Znth_cons by lia. replace (i1 + 1 - 1) with i1 by lia.
           rewrite Znth_cons by lia. auto.
        -- rewrite Znth_cons by lia. replace (i2 + 1 - 1) with i2 by lia.
           rewrite Znth_cons by lia. auto.
Qed.

(* ===== occurs_once bridges ===== *)

Lemma occurs_once_of_notdup : forall (input: list Z) (v: Z),
  In v input -> ~ two_idx input v -> occurs_once input v.
Proof.
  intros input v HIn Hnt.
  apply In_Znth_Z in HIn. destruct HIn as [i [Hi Hval]].
  exists i. unfold occurs_once_at.
  split; [ exact Hi |]. split; [ exact Hval |].
  intros k Hk Hkv.
  destruct (Z.eq_dec k i) as [He | He]; auto.
  exfalso. apply Hnt. unfold two_idx.
  exists k, i. repeat split; try lia; auto.
Qed.

Lemma notdup_of_occurs : forall (input: list Z) (v: Z),
  occurs_once input v -> ~ two_idx input v.
Proof.
  intros input v [i [Hi [Hiv Huniq]]] [j1 [j2 [Hj1 [Hj2 [Hne [Hj1v Hj2v]]]]]].
  assert (j1 = i) by (apply Huniq; auto).
  assert (j2 = i) by (apply Huniq; auto).
  apply Hne. congruence.
Qed.

(* ===== the main correctness lemma ===== *)

Lemma problem_26_spec_final : forall (input: list Z),
  problem_26_spec input (filter_not_in (duplicate_values [] [] input) input).
Proof.
  intros input.
  set (D := duplicate_values [] [] input).
  set (O := filter_not_in D input).
  unfold problem_26_spec. repeat split.
  - (* part 1 *)
    intros j Hj.
    assert (HInO : In (Znth j O 0) O) by (apply Znth_In_Z; auto).
    apply filter_In_iff in HInO. destruct HInO as [HInInput HnotD].
    apply occurs_once_of_notdup; auto.
    intro Hnt. apply HnotD. unfold D. apply dup_iff_twoidx. auto.
  - (* part 2 *)
    intros i Hi Hocc.
    assert (Hocc' : occurs_once input (Znth i input 0)) by (exists i; auto).
    apply filter_In_iff. split.
    + apply Znth_In_Z; auto.
    + unfold D. rewrite dup_iff_twoidx. apply notdup_of_occurs; auto.
  - (* part 3 *)
    intros j1 j2 Hj1 Hj2.
    apply (filter_order D input j1 j2); auto.
Qed.

(* ===== sublist helpers for the loop VCs ===== *)

Lemma sublist0_snoc : forall (l: list Z) (i: Z),
  0 <= i < Zlength l -> sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0].
Proof.
  intros. rewrite (sublist_split 0 (i + 1) i l) by lia.
  erewrite sublist_single by lia. reflexivity.
Qed.

Lemma sublist0_nil : forall (l: list Z), sublist 0 0 l = [].
Proof. intros. apply Zsublist_nil. lia. Qed.

Lemma sublist0_full : forall (l: list Z), sublist 0 (Zlength l) l = l.
Proof. intros. apply sublist_self. reflexivity. Qed.

(* ===== duplicates are a subset of seen ===== *)
Lemma dup_incl_seen : forall (l: list Z) (x: Z),
  In x (duplicate_values [] [] l) -> In x (seen_values l).
Proof.
  intros l x H. rewrite dup_iff_twoidx in H.
  destruct H as [i [j [Hi [Hj [Hij [Hix Hjx]]]]]].
  rewrite seen_In. rewrite <- Hix. apply Znth_In_Z; auto.
Qed.

(* ===== first-loop step lemmas ===== *)
Lemma rdfl_init : forall input, remove_duplicates_first_loop input 0 [] [].
Proof.
  intros. unfold remove_duplicates_first_loop. rewrite !sublist0_nil.
  pose proof (Zlength_nonneg input). repeat split; try lia; try reflexivity.
Qed.

Lemma rdfl_step_dup : forall input i has1 has2,
  0 <= i < Zlength input ->
  remove_duplicates_first_loop input i has1 has2 ->
  In (Znth i input 0) has1 ->
  ~ In (Znth i input 0) has2 ->
  remove_duplicates_first_loop input (i + 1) has1 (has2 ++ [Znth i input 0]).
Proof.
  intros input i has1 has2 Hi [Hib [Hh1 Hh2]] Hc1 Hc2.
  unfold remove_duplicates_first_loop. split; [ lia | split ].
  - rewrite sublist0_snoc by lia. rewrite seen_values_snoc. rewrite <- Hh1.
    destruct (in_dec Z.eq_dec (Znth i input 0) has1) as [Hin|Hnin];
      [ reflexivity | contradiction ].
  - rewrite sublist0_snoc by lia. rewrite duplicate_values_snoc.
    rewrite <- Hh2, <- Hh1.
    destruct (in_dec Z.eq_dec (Znth i input 0) has2) as [Hin|Hnin]; [ contradiction |].
    destruct (in_dec Z.eq_dec (Znth i input 0) has1) as [Hin2|Hnin2];
      [ reflexivity | contradiction ].
Qed.

Lemma rdfl_step_new : forall input i has1 has2,
  0 <= i < Zlength input ->
  remove_duplicates_first_loop input i has1 has2 ->
  ~ In (Znth i input 0) has1 ->
  ~ In (Znth i input 0) has2 ->
  remove_duplicates_first_loop input (i + 1) (has1 ++ [Znth i input 0]) has2.
Proof.
  intros input i has1 has2 Hi [Hib [Hh1 Hh2]] Hc1 Hc2.
  unfold remove_duplicates_first_loop. split; [ lia | split ].
  - rewrite sublist0_snoc by lia. rewrite seen_values_snoc. rewrite <- Hh1.
    destruct (in_dec Z.eq_dec (Znth i input 0) has1) as [Hin|Hnin];
      [ contradiction | reflexivity ].
  - rewrite sublist0_snoc by lia. rewrite duplicate_values_snoc.
    rewrite <- Hh2, <- Hh1.
    destruct (in_dec Z.eq_dec (Znth i input 0) has2) as [Hin|Hnin]; [ contradiction |].
    destruct (in_dec Z.eq_dec (Znth i input 0) has1) as [Hin2|Hnin2];
      [ contradiction | reflexivity ].
Qed.

Lemma rdfl_step_skip : forall input i has1 has2,
  0 <= i < Zlength input ->
  remove_duplicates_first_loop input i has1 has2 ->
  In (Znth i input 0) has2 ->
  remove_duplicates_first_loop input (i + 1) has1 has2.
Proof.
  intros input i has1 has2 Hi [Hib [Hh1 Hh2]] Hc.
  assert (Hc1 : In (Znth i input 0) has1).
  { rewrite Hh1. apply dup_incl_seen. rewrite <- Hh2. exact Hc. }
  unfold remove_duplicates_first_loop. split; [ lia | split ].
  - rewrite sublist0_snoc by lia. rewrite seen_values_snoc. rewrite <- Hh1.
    destruct (in_dec Z.eq_dec (Znth i input 0) has1) as [Hin|Hnin];
      [ reflexivity | contradiction ].
  - rewrite sublist0_snoc by lia. rewrite duplicate_values_snoc. rewrite <- Hh2.
    destruct (in_dec Z.eq_dec (Znth i input 0) has2) as [Hin|Hnin];
      [ reflexivity | contradiction ].
Qed.

Lemma rdfl_at_full : forall input has1 has2,
  remove_duplicates_first_loop input (Zlength input) has1 has2 ->
  has2 = duplicate_values [] [] input /\ has1 = seen_values input.
Proof.
  intros input has1 has2 [Hib [Hh1 Hh2]].
  rewrite sublist0_full in Hh1, Hh2. auto.
Qed.

(* ===== second-loop step lemmas ===== *)
Lemma rdsl_init : forall input has2,
  remove_duplicates_second_loop input has2 0 [].
Proof.
  intros. unfold remove_duplicates_second_loop. rewrite sublist0_nil.
  pose proof (Zlength_nonneg input). split; [ lia | reflexivity ].
Qed.

Lemma rdsl_step_keep : forall input has2 i output,
  0 <= i < Zlength input ->
  remove_duplicates_second_loop input has2 i output ->
  ~ In (Znth i input 0) has2 ->
  remove_duplicates_second_loop input has2 (i + 1) (output ++ [Znth i input 0]).
Proof.
  intros input has2 i output Hi [Hib Hout] Hc.
  unfold remove_duplicates_second_loop. split; [ lia |].
  rewrite sublist0_snoc by lia. rewrite filter_not_in_snoc. rewrite <- Hout.
  destruct (in_dec Z.eq_dec (Znth i input 0) has2) as [Hin|Hnin];
    [ contradiction | reflexivity ].
Qed.

Lemma rdsl_step_skip : forall input has2 i output,
  0 <= i < Zlength input ->
  remove_duplicates_second_loop input has2 i output ->
  In (Znth i input 0) has2 ->
  remove_duplicates_second_loop input has2 (i + 1) output.
Proof.
  intros input has2 i output Hi [Hib Hout] Hc.
  unfold remove_duplicates_second_loop. split; [ lia |].
  rewrite sublist0_snoc by lia. rewrite filter_not_in_snoc. rewrite <- Hout.
  destruct (in_dec Z.eq_dec (Znth i input 0) has2) as [Hin|Hnin].
  - rewrite app_nil_r. reflexivity.
  - contradiction.
Qed.

Lemma rdsl_at_full : forall input has2 output,
  remove_duplicates_second_loop input has2 (Zlength input) output ->
  output = filter_not_in has2 input.
Proof.
  intros input has2 output [Hib Hout]. rewrite sublist0_full in Hout. auto.
Qed.

Lemma problem_26_spec_final_gen : forall input has2 output,
  has2 = duplicate_values [] [] input ->
  output = filter_not_in has2 input ->
  problem_26_spec input output.
Proof. intros. subst. apply problem_26_spec_final. Qed.

(* ============================================================= *)
(* ==================  WITNESS PROOFS  ========================== *)
(* ============================================================= *)

(* ---------- contains ---------- *)

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold list_not_contains. rewrite sublist0_nil. simpl. auto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  replace (i - 0) with i in * by lia.
  unfold list_not_contains in *.
  rewrite sublist0_snoc by lia. rewrite in_app_iff.
  intros [HH | HH].
  - contradiction.
  - simpl in HH. destruct HH as [HH | HH]; [ congruence | contradiction ].
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold list_not_contains in *.
  match goal with
  | H : ~ In _ (sublist 0 i l) |- _ =>
      replace i with (Zlength l) in H by lia;
      rewrite sublist0_full in H; exact H
  end.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold list_contains.
  replace (i - 0) with i in * by lia.
  match goal with
  | H : Znth i l 0 = x_pre |- _ =>
      rewrite <- H; apply Znth_In_Z; lia
  end.
Qed.

(* ---------- p026_remove_duplicates ---------- *)

Lemma proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z). Exists (@nil Z).
  sep_apply (IntArray.undef_full_split_to_undef_seg retval_3 0 numbers_size_pre ltac:(lia)).
  sep_apply (IntArray.undef_full_split_to_undef_seg retval_4 0 numbers_size_pre ltac:(lia)).
  rewrite (IntArray.undef_seg_empty retval_3 0).
  rewrite (IntArray.undef_seg_empty retval_4 0).
  rewrite (IntArray.seg_empty retval_3 0 0).
  rewrite (IntArray.seg_empty retval_4 0 0).
  entailer!.
  apply rdfl_init.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_1 : p026_remove_duplicates_entail_wit_6_1.
Proof.
  pre_process.
  Exists (has2_l_2 ++ [Znth i input_l 0]). Exists has1_l_2.
  entailer!.
  all: try (apply rdfl_step_dup; try lia; unfold list_contains, list_not_contains in *; assumption).
  all: try (rewrite Zlength_app_cons; lia).
  all: try lia.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_2 : p026_remove_duplicates_entail_wit_6_2.
Proof.
  pre_process.
  Exists has2_l_2. Exists (has1_l_2 ++ [Znth i input_l 0]).
  entailer!.
  all: try (apply rdfl_step_new; try lia; unfold list_contains, list_not_contains in *; assumption).
  all: try (rewrite Zlength_app_cons; lia).
  all: try lia.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_3 : p026_remove_duplicates_entail_wit_6_3.
Proof.
  pre_process.
  Exists has2_l_2. Exists has1_l_2.
  entailer!.
  all: try (apply rdfl_step_skip; try lia; unfold list_contains, list_not_contains in *; assumption).
  all: try lia.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_7 : p026_remove_duplicates_entail_wit_7.
Proof.
  pre_process.
  Exists (@nil Z). Exists has2_l_2. Exists has1_l_2.
  sep_apply (IntArray.undef_full_split_to_undef_seg data 0 numbers_size_pre ltac:(lia)).
  rewrite (IntArray.undef_seg_empty data 0).
  rewrite (IntArray.seg_empty data 0 0).
  entailer!.
  all: try apply rdsl_init.
  all: try (replace numbers_size_pre with i by lia; assumption).
  all: try assumption.
  all: try lia.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_1 : p026_remove_duplicates_entail_wit_8_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ [Znth i input_l 0]). Exists has2_l_2. Exists has1_l_2.
  entailer!.
  all: try (apply rdsl_step_keep; try lia; unfold list_not_contains in *; assumption).
  all: try (rewrite Zlength_app_cons; lia).
  all: try lia.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_2 : p026_remove_duplicates_entail_wit_8_2.
Proof.
  pre_process.
  Exists output_l_2. Exists has2_l_2. Exists has1_l_2.
  entailer!.
  all: try (apply rdsl_step_skip; try lia; unfold list_contains in *; assumption).
  all: try lia.
Qed.

Lemma proof_of_p026_remove_duplicates_return_wit_1 : p026_remove_duplicates_return_wit_1.
Proof.
  pre_process.
  Exists data_2. Exists output_l_2. Exists output_size_2.
  pose proof (Zlength_nonneg output_l_2).
  entailer!.
  match goal with
  | Hf : remove_duplicates_first_loop input_l ?n has1_l has2_l |- _ =>
      replace n with (Zlength input_l) in Hf by lia;
      apply rdfl_at_full in Hf; destruct Hf as [Hd Hseen]
  end.
  match goal with
  | Hs : remove_duplicates_second_loop input_l has2_l ?k output_l_2 |- _ =>
      replace k with (Zlength input_l) in Hs by lia;
      apply rdsl_at_full in Hs
  end.
  apply (problem_26_spec_final_gen input_l has2_l output_l_2); assumption.
Qed.

(* ---------- pure side-conditions for calls ---------- *)

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_6_pure : p026_remove_duplicates_partial_solve_wit_6_pure.
Proof.
  pre_process. pose proof (Zlength_nonneg has2_l). entailer!.
Qed.

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_7_pure : p026_remove_duplicates_partial_solve_wit_7_pure.
Proof.
  pre_process. pose proof (Zlength_nonneg has1_l). entailer!.
Qed.

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_11_pure : p026_remove_duplicates_partial_solve_wit_11_pure.
Proof.
  pre_process. pose proof (Zlength_nonneg has2_l). entailer!.
Qed.

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_13_pure : p026_remove_duplicates_partial_solve_wit_13_pure.
Proof.
  pre_process. pose proof (Zlength_nonneg has1_l). entailer!.
Qed.

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_14_pure : p026_remove_duplicates_partial_solve_wit_14_pure.
Proof.
  pre_process. pose proof (Zlength_nonneg has2_l). entailer!.
Qed.
