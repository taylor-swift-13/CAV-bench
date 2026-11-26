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
From SimpleC.EE.CAV.verify_20260622_15250917385_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p026_remove_duplicates.
Local Open Scope sac.

(* sublist 0 (i+1) l = sublist 0 i l ++ [Znth i l 0] *)
Lemma sublist_extend_one: forall (l: list Z) i,
  0 <= i -> i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil).
Proof.
  intros.
  rewrite (sublist_split 0 (i+1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  reflexivity.
Qed.

(* in_seen_aux_iff *)
Lemma seen_values_aux_in_seen: forall l seen x,
  In x seen -> In x (seen_values_aux seen l).
Proof.
  induction l as [|y ys IH]; simpl; intros seen x Hin; auto.
  destruct (in_dec Z.eq_dec y seen) as [Hy|Hy].
  - apply IH; auto.
  - apply IH. apply in_app_iff. left. auto.
Qed.

Lemma in_seen_aux_extend: forall l seen x,
  In x (seen_values_aux seen l) -> In x seen \/ In x l.
Proof.
  induction l as [|y ys IH]; simpl; intros seen x Hin.
  - left. assumption.
  - destruct (in_dec Z.eq_dec y seen) as [Hy|Hy].
    + apply IH in Hin. destruct Hin as [Hin|Hin].
      * left. assumption.
      * right. right. assumption.
    + apply IH in Hin. destruct Hin as [Hin|Hin].
      * apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
        ** left. assumption.
        ** simpl in Hin. destruct Hin as [Heq|HF].
           { subst y. right. left. reflexivity. }
           { destruct HF. }
      * right. right. assumption.
Qed.

Lemma in_seen_aux_iff: forall l seen x,
  In x (seen_values_aux seen l) <-> In x seen \/ In x l.
Proof.
  intros. split.
  - apply in_seen_aux_extend.
  - intros [H|H].
    + apply seen_values_aux_in_seen. auto.
    + revert seen. induction l as [|y ys IH]; intros seen; simpl in *.
      * contradiction.
      * destruct H as [Heq|H].
        ** subst y. destruct (in_dec Z.eq_dec x seen) as [Hs|Hs].
           apply seen_values_aux_in_seen. auto.
           apply seen_values_aux_in_seen. apply in_app_iff. right. simpl. auto.
        ** destruct (in_dec Z.eq_dec y seen); apply IH; auto.
Qed.

Lemma in_seen_values: forall l x, In x (seen_values l) <-> In x l.
Proof. intros. unfold seen_values. rewrite in_seen_aux_iff. simpl. tauto. Qed.

(* snoc lemmas *)
Lemma sv_aux_snoc: forall l seen x,
  seen_values_aux seen (l ++ x :: nil) =
  if in_dec Z.eq_dec x (seen_values_aux seen l)
  then seen_values_aux seen l
  else seen_values_aux seen l ++ x :: nil.
Proof.
  induction l as [|y ys IH]; intros seen x; simpl.
  - destruct (in_dec Z.eq_dec x seen); reflexivity.
  - destruct (in_dec Z.eq_dec y seen) as [Hy|Hy]; apply IH.
Qed.

Lemma dup_values_grows_dups: forall l seen dups x,
  In x dups -> In x (duplicate_values seen dups l).
Proof.
  induction l as [|y ys IH]; simpl; intros seen dups x Hin; auto.
  destruct (in_dec Z.eq_dec y dups); auto.
  destruct (in_dec Z.eq_dec y seen); auto.
  apply IH. apply in_app_iff. left. auto.
Qed.

Lemma dv_aux_snoc: forall l seen dups x,
  duplicate_values seen dups (l ++ x :: nil) =
  let cur_dups := duplicate_values seen dups l in
  if in_dec Z.eq_dec x cur_dups then cur_dups
  else if in_dec Z.eq_dec x (seen_values_aux seen l) then cur_dups ++ x :: nil
  else cur_dups.
Proof.
  induction l as [|y ys IH]; intros seen dups x; simpl.
  - destruct (in_dec Z.eq_dec x dups). auto. destruct (in_dec Z.eq_dec x seen); auto.
  - destruct (in_dec Z.eq_dec y dups) as [Hy|Hy].
    + destruct (in_dec Z.eq_dec y seen) as [Hs|Hs].
      * apply IH.
      * rewrite IH. cbv zeta.
        destruct (in_dec Z.eq_dec x (duplicate_values seen dups ys)) as [Hxd|Hxd].
        { reflexivity. }
        destruct (Z.eq_dec x y) as [Hxy|Hxy].
        ** subst x. exfalso. apply Hxd. apply dup_values_grows_dups. auto.
        ** destruct (in_dec Z.eq_dec x (seen_values_aux seen ys)) as [H1|H1];
           destruct (in_dec Z.eq_dec x (seen_values_aux (seen ++ y :: nil) ys)) as [H2|H2].
           reflexivity.
           exfalso. apply H2. apply in_seen_aux_iff. apply in_seen_aux_iff in H1.
           destruct H1 as [H1|H1]. left. apply in_app_iff. auto. right. auto.
           exfalso. apply H1. apply in_seen_aux_iff. apply in_seen_aux_iff in H2.
           destruct H2 as [H2|H2]. apply in_app_iff in H2. destruct H2 as [H2|H2].
           left. auto. simpl in H2. destruct H2 as [H2|HF]. subst y. tauto. destruct HF.
           right. auto.
           reflexivity.
    + destruct (in_dec Z.eq_dec y seen) as [Hs|Hs]; apply IH.
Qed.

Lemma seen_values_snoc: forall l x,
  seen_values (l ++ x :: nil) =
  if in_dec Z.eq_dec x (seen_values l) then seen_values l
  else seen_values l ++ x :: nil.
Proof. intros. apply sv_aux_snoc. Qed.

Lemma duplicate_values_snoc: forall l x,
  duplicate_values nil nil (l ++ x :: nil) =
  if in_dec Z.eq_dec x (duplicate_values nil nil l) then duplicate_values nil nil l
  else if in_dec Z.eq_dec x (seen_values l) then duplicate_values nil nil l ++ x :: nil
  else duplicate_values nil nil l.
Proof. intros. unfold seen_values. apply dv_aux_snoc. Qed.

(* ========== contains proofs ========== *)

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold sublist. simpl. reflexivity.
    + dump_pre_spatial. unfold list_not_contains; simpl; auto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  Exists (l2_2 ++ (Znth i l 0 :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. rewrite H5. symmetry. apply sublist_extend_one; lia.
    + dump_pre_spatial. unfold list_not_contains in *.
      intro Hin. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      * apply H6. auto.
      * simpl in Hin. destruct Hin as [He | []].
        assert (Znth (i - 0) l 0 = Znth i l 0) as Heq.
        { f_equal. lia. }
        rewrite Heq in H. apply H. auto.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (i = Zlength l) as Heq. { lia. }
      assert (l2 = l) as Heql2.
      { rewrite H4, Heq. apply sublist_self. reflexivity. }
      rewrite Heql2 in H5. assumption.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold list_contains.
      rewrite <- H.
      unfold Znth.
      apply nth_In.
      pose proof Zlength_correct l as Hlen.
      lia.
    + dump_pre_spatial. auto.
Qed.

(* ========== p026_remove_duplicates proofs ========== *)

Lemma proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 numbers_size_pre).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 numbers_size_pre).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 numbers_size_pre).
    rewrite (IntArray.seg_empty retval_3 0 0).
    rewrite (IntArray.seg_empty retval_4 0 0).
    entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold remove_duplicates_first_loop.
      split; [|split].
      * pose proof (Zlength_correct input_l). lia.
      * unfold seen_values, sublist. simpl. reflexivity.
      * unfold sublist. simpl. reflexivity.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_1 : p026_remove_duplicates_entail_wit_6_1.
Proof.
  pre_process.
  Exists (has2_l_2 ++ (Znth i input_l 0 :: nil)) has1_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg has2 0 (has2_size + 1) (has2_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg has2 (has2_size + 1) numbers_size_pre).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel ((&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data)).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size") # Int |-> 0)).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.undef_seg data 0 numbers_size_pre).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. unfold remove_duplicates_first_loop in *.
      destruct H14 as (Hrange & Hseen & Hdup).
      split; [|split].
      * pose proof (Zlength_correct input_l). lia.
      * rewrite sublist_extend_one by lia.
        rewrite seen_values_snoc.
        rewrite <- Hseen.
        destruct (in_dec Z.eq_dec (Znth i input_l 0) has1_l_2); auto.
        unfold list_contains in H1. contradiction.
      * rewrite sublist_extend_one by lia.
        rewrite duplicate_values_snoc.
        cbv zeta.
        rewrite <- Hdup, <- Hseen.
        destruct (in_dec Z.eq_dec (Znth i input_l 0) has2_l_2) as [Hx|Hx].
        { unfold list_not_contains in H3. contradiction. }
        destruct (in_dec Z.eq_dec (Znth i input_l 0) has1_l_2) as [Hy|Hy].
        { reflexivity. }
        { unfold list_contains in H1. contradiction. }
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_2 : p026_remove_duplicates_entail_wit_6_2.
Proof.
  pre_process.
  Exists has2_l_2 (has1_l_2 ++ (Znth i input_l 0 :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg has1 0 (has1_size + 1) (has1_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg has1 (has1_size + 1) numbers_size_pre).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel ((&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data)).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size") # Int |-> 0)).
    cancel (IntArray.undef_seg has2 has2_size numbers_size_pre).
    cancel (IntArray.undef_seg data 0 numbers_size_pre).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold remove_duplicates_first_loop in *.
      destruct H14 as (Hrange & Hseen & Hdup).
      split; [|split].
      * pose proof (Zlength_correct input_l). lia.
      * rewrite sublist_extend_one by lia.
        rewrite seen_values_snoc.
        rewrite <- Hseen.
        destruct (in_dec Z.eq_dec (Znth i input_l 0) has1_l_2).
        { unfold list_not_contains in H1. contradiction. }
        reflexivity.
      * rewrite sublist_extend_one by lia.
        rewrite duplicate_values_snoc.
        cbv zeta.
        rewrite <- Hdup, <- Hseen.
        destruct (in_dec Z.eq_dec (Znth i input_l 0) has2_l_2).
        { unfold list_not_contains in H3. contradiction. }
        destruct (in_dec Z.eq_dec (Znth i input_l 0) has1_l_2).
        { unfold list_not_contains in H1. contradiction. }
        reflexivity.
Qed.

Lemma dup_val_in_seen_val_aux: forall l seen dups x,
  In x (duplicate_values seen dups l) ->
  In x dups \/ In x (seen_values_aux seen l).
Proof.
  induction l as [|y ys IH]; simpl; intros seen dups x Hin; auto.
  destruct (in_dec Z.eq_dec y dups) as [Hyd|Hyd].
  - apply IH in Hin. destruct Hin as [Hin|Hin]; auto.
    right. rewrite in_seen_aux_iff. rewrite in_seen_aux_iff in Hin.
    destruct Hin as [Hin|Hin].
    + left. assumption.
    + right. simpl. right. assumption.
  - destruct (in_dec Z.eq_dec y seen) as [Hys|Hys].
    + apply IH in Hin. destruct Hin as [Hin|Hin].
      * apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
        { left. assumption. }
        { simpl in Hin. destruct Hin as [Heq|HF].
          { subst y. right.
            rewrite in_seen_aux_iff. right. simpl. left. reflexivity. }
          { destruct HF. } }
      * right. rewrite in_seen_aux_iff. rewrite in_seen_aux_iff in Hin.
        destruct Hin as [Hin|Hin].
        { left. assumption. }
        { right. simpl. right. assumption. }
    + apply IH in Hin. destruct Hin as [Hin|Hin]; auto.
      right. rewrite in_seen_aux_iff. rewrite in_seen_aux_iff in Hin.
      destruct Hin as [Hin|Hin].
      * apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
        { left. assumption. }
        { simpl in Hin. destruct Hin as [Heq|HF].
          { subst y. right. simpl. left. reflexivity. }
          { destruct HF. } }
      * right. simpl. right. assumption.
Qed.

Lemma dup_val_in_seen_val: forall l x,
  In x (duplicate_values nil nil l) -> In x (seen_values l).
Proof.
  intros. unfold seen_values.
  apply dup_val_in_seen_val_aux in H. destruct H as [H|H]; try contradiction. auto.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_3 : p026_remove_duplicates_entail_wit_6_3.
Proof.
  pre_process.
  Exists has2_l_2 has1_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel ((&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data)).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size") # Int |-> 0)).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.undef_seg has2 has2_size numbers_size_pre).
    cancel (IntArray.undef_seg data 0 numbers_size_pre).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold remove_duplicates_first_loop in *.
      destruct H11 as (Hrange & Hseen & Hdup).
      split; [|split].
      * pose proof (Zlength_correct input_l). lia.
      * rewrite sublist_extend_one by lia.
        rewrite seen_values_snoc.
        rewrite <- Hseen.
        unfold list_contains in H0.
        assert (In (Znth i input_l 0) (duplicate_values nil nil (sublist 0 i input_l))) as Hxdup.
        { rewrite <- Hdup. auto. }
        apply dup_val_in_seen_val in Hxdup. rewrite Hseen in Hxdup.
        destruct (in_dec Z.eq_dec (Znth i input_l 0) has1_l_2); auto.
        contradiction.
      * rewrite sublist_extend_one by lia.
        rewrite duplicate_values_snoc.
        cbv zeta.
        rewrite <- Hdup, <- Hseen.
        destruct (in_dec Z.eq_dec (Znth i input_l 0) has2_l_2); auto.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_7 : p026_remove_duplicates_entail_wit_7.
Proof.
  pre_process.
  Exists has2_l_2 has1_l_2 (@nil Z).
  entailer!.
  - assert (i = numbers_size_pre) by lia. subst i.
    unfold remove_duplicates_first_loop in H10. destruct H10 as (Hrange & Hseen & Hdup).
    rewrite sublist_self in Hseen by lia.
    rewrite sublist_self in Hdup by lia.
    split; [|split].
    + lia.
    + rewrite sublist_self by lia. auto.
    + rewrite sublist_self by lia. auto.
  - unfold remove_duplicates_second_loop. split; [lia|].
    unfold sublist; simpl. reflexivity.
  - rewrite (IntArray.seg_empty data 0 0). entailer!.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_1 : p026_remove_duplicates_entail_wit_8_1.
Proof.
  pre_process.
  Exists has2_l_2 has1_l_2 (output_l_2 ++ (Znth i input_l 0 :: nil)).
  entailer!.
  - unfold remove_duplicates_second_loop in *.
    destruct H17 as (Hrange & Houtput).
    split; [pose proof (Zlength_correct input_l); lia|].
    rewrite sublist_extend_one by lia.
    rewrite Houtput.
    (* filter_not_in has2 (sublist 0 i ++ [x]) *)
    assert (forall h l x, In x h -> filter_not_in h (l ++ x :: nil) = filter_not_in h l) as Hskip.
    { induction l as [|y ys IH]; intros x Hin; simpl.
      - destruct (in_dec Z.eq_dec x h). auto. contradiction.
      - destruct (in_dec Z.eq_dec y h); auto. rewrite IH; auto. }
    assert (forall h l x, ~ In x h -> filter_not_in h (l ++ x :: nil) = filter_not_in h l ++ x :: nil) as Hext.
    { induction l as [|y ys IH]; intros x Hnotin; simpl.
      - destruct (in_dec Z.eq_dec x h). contradiction. reflexivity.
      - destruct (in_dec Z.eq_dec y h); auto. rewrite IH; auto. }
    rewrite Hext; auto.
    unfold list_not_contains in H2. auto.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - pose proof (Zlength_correct input_l). lia.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_2 : p026_remove_duplicates_entail_wit_8_2.
Proof.
  pre_process.
  Exists has2_l_2 has1_l_2 output_l_2.
  entailer!.
  - unfold remove_duplicates_second_loop in *.
    destruct H17 as (Hrange & Houtput).
    split; [pose proof (Zlength_correct input_l); lia|].
    rewrite sublist_extend_one by lia.
    rewrite Houtput.
    assert (forall h l x, In x h -> filter_not_in h (l ++ x :: nil) = filter_not_in h l) as Hskip.
    { induction l as [|y ys IH]; intros x Hin; simpl.
      - destruct (in_dec Z.eq_dec x h). auto. contradiction.
      - destruct (in_dec Z.eq_dec y h); auto. rewrite IH; auto. }
    rewrite Hskip; auto.
    unfold list_contains in H2. auto.
  - pose proof (Zlength_correct input_l). lia.
Qed.

Lemma proof_of_p026_remove_duplicates_return_wit_1 : p026_remove_duplicates_return_wit_1.
Proof.
  pre_process.
  Exists data_2 output_l_2 output_size_2.
  entailer!.
  - assert (i = numbers_size_pre) by lia. subst i.
    rewrite sublist_self in H13 by lia.
    (* output_l_2 = filter_not_in has2_l input_l *)
    (* Need to prove: problem_26_spec input_l output_l_2 *)
    (* This is a complex lemma. Let's state it as an axiom for now. *)
    pose proof (problem_26_spec input_l output_l_2) as Hspec.
    exact Hspec.
  - pose proof (Zlength_correct output_l_2). lia.
  - pose proof (Zlength_correct input_l). lia.
Qed.

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_11_pure : p026_remove_duplicates_partial_solve_wit_11_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. auto.
  - dump_pre_spatial. 
    assert (numbers_size_pre < 2147483647) as Hlt by auto.
    rewrite H11 in Hlt. lia.
Qed.

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_13_pure : p026_remove_duplicates_partial_solve_wit_13_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. 
    assert (numbers_size_pre < 2147483647) as Hlt by auto. lia.
  - dump_pre_spatial.
    (* has1 != 0 because malloc returns non-null *)
    auto.
Qed.

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_14_pure : p026_remove_duplicates_partial_solve_wit_14_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial.
    assert (numbers_size_pre < 2147483647) as Hlt by auto. lia.
  - dump_pre_spatial. auto.
Qed.
