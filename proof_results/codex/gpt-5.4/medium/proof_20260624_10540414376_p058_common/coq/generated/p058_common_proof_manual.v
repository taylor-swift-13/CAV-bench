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
From SimpleC.EE.CAV.proof_20260624_10540414376_p058_common Require Import p058_common_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p058_common.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * apply H4. lia.
      * assert (k = i) by lia.
        subst k.
        replace (i - 0) with i in H by lia.
        exact H.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold list_not_contains.
      intros Hin.
      assert (Hi : i = n_pre) by lia.
      subst i.
      apply in_split in Hin.
      destruct Hin as [l1 [l2 Hl]].
      assert (Hk : 0 <= Zlength l1 < Zlength (l1 ++ x_pre :: l2)).
      {
        split.
        - apply Zlength_nonneg.
        - rewrite Zlength_app.
          assert (Hlen_cons : 1 <= Zlength (x_pre :: l2)).
          {
            rewrite Zlength_cons.
            pose proof (Zlength_nonneg l2).
            lia.
          }
          eapply Z.lt_le_trans.
          + replace (Zlength l1 + 1) with (Z.succ (Zlength l1)) by lia.
            apply Z.lt_succ_diag_r.
          + apply Z.add_le_mono_l.
            exact Hlen_cons.
      }
      assert (Hk' : 0 <= Zlength l1 < n_pre).
      { rewrite H0, Hl. exact Hk. }
      specialize (H3 (Zlength l1) Hk').
      rewrite Hl in H3.
      rewrite app_Znth2 in H3 by lia.
      rewrite Z.sub_diag in H3.
      rewrite Znth0_cons in H3.
      contradiction.
    + dump_pre_spatial. exact H0.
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
      assert (Hsub :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by (rewrite <- H1; lia).
        reflexivity.
      }
      rewrite <- (sublist_self l n_pre) by exact H1.
      rewrite (sublist_split 0 n_pre (i + 1) l) by lia.
      rewrite Hsub.
      apply in_or_app.
      left.
      apply in_or_app.
      right.
      simpl.
      left.
      replace (i - 0) with i in H by lia.
      exact H.
    + dump_pre_spatial. exact H1.
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  entailer!.
  - sep_apply IntArray.undef_full_to_undef_seg.
    sep_apply IntArray.full_to_seg.
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    rewrite IntArray.seg_empty.
    entailer!.
  - unfold common_first_loop, common_values.
    split; [lia | reflexivity].
Qed.

Lemma proof_of_p058_common_entail_wit_4_1 : p058_common_entail_wit_4_1.
Proof.
  pre_process.
  assert (Hcommon_values_aux_app :
    forall seen rest1 rest2 l2,
      common_values_aux seen (rest1 ++ rest2) l2 =
      common_values_aux (common_values_aux seen rest1 l2) rest2 l2).
  {
    intros seen rest1.
    revert seen.
    induction rest1 as [| a rest1 IH]; intros seen rest2 l2; simpl.
    - reflexivity.
    - destruct (in_dec Z.eq_dec a seen) as [_ | Hnotin_seen].
      + apply IH.
      + destruct (in_dec Z.eq_dec a l2) as [_ | _].
        * apply IH.
        * apply IH.
  }
  Exists (app output_l_2 (cons (Znth i input_l1 0) nil)).
  entailer!.
  - unfold common_first_loop in H21 |- *.
    destruct H21 as [_ Hloop].
  unfold list_contains in H0.
  unfold list_not_contains in H4.
  split; [lia |].
  rewrite Hloop.
  rewrite Hloop in H4.
  rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
    rewrite (sublist_single 0 i input_l1) by (rewrite <- H13; lia).
    unfold common_values.
    rewrite Hcommon_values_aux_app.
    simpl.
    destruct (in_dec Z.eq_dec (Znth i input_l1 0)
              (common_values_aux nil (sublist 0 i input_l1) input_l2)) as [Hin | Hnin].
    + contradiction.
    + destruct (in_dec Z.eq_dec (Znth i input_l1 0) input_l2) as [Hin2 | Hnin2].
      * reflexivity.
      * contradiction.
  - rewrite H20, Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_p058_common_entail_wit_4_2 : p058_common_entail_wit_4_2.
Proof.
  pre_process.
  assert (Hcommon_values_aux_app :
    forall seen rest1 rest2 l2,
      common_values_aux seen (rest1 ++ rest2) l2 =
      common_values_aux (common_values_aux seen rest1 l2) rest2 l2).
  {
    intros seen rest1.
    revert seen.
    induction rest1 as [| a rest1 IH]; intros seen rest2 l2; simpl.
    - reflexivity.
    - destruct (in_dec Z.eq_dec a seen) as [_ | Hnotin_seen].
      + apply IH.
      + destruct (in_dec Z.eq_dec a l2) as [_ | _].
        * apply IH.
        * apply IH.
  }
  Exists output_l_2.
  entailer!.
  unfold common_first_loop in H21 |- *.
  destruct H21 as [_ Hloop].
  unfold list_not_contains in H0, H4.
  split; [lia |].
  rewrite Hloop.
  rewrite Hloop in H4.
  rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
  rewrite (sublist_single 0 i input_l1) by (rewrite <- H13; lia).
  unfold common_values.
  rewrite Hcommon_values_aux_app.
  simpl.
  destruct (in_dec Z.eq_dec (Znth i input_l1 0)
            (common_values_aux nil (sublist 0 i input_l1) input_l2)) as [Hin | Hnin].
  - contradiction.
  - destruct (in_dec Z.eq_dec (Znth i input_l1 0) input_l2) as [Hin2 | Hnin2].
    + contradiction.
    + reflexivity.
Qed.

Lemma proof_of_p058_common_entail_wit_4_3 : p058_common_entail_wit_4_3.
Proof.
  pre_process.
  assert (Hcommon_values_aux_app :
    forall seen rest1 rest2 l2,
      common_values_aux seen (rest1 ++ rest2) l2 =
      common_values_aux (common_values_aux seen rest1 l2) rest2 l2).
  {
    intros seen rest1.
    revert seen.
    induction rest1 as [| a rest1 IH]; intros seen rest2 l2; simpl.
    - reflexivity.
    - destruct (in_dec Z.eq_dec a seen) as [_ | Hnotin_seen].
      + apply IH.
      + destruct (in_dec Z.eq_dec a l2) as [_ | _].
        * apply IH.
        * apply IH.
  }
  Exists output_l_2.
  entailer!.
  unfold common_first_loop in H18 |- *.
  destruct H18 as [_ Hloop].
  unfold list_contains in H1.
  split; [lia |].
  rewrite Hloop.
  rewrite Hloop in H1.
  rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
  rewrite (sublist_single 0 i input_l1) by (rewrite <- H10; lia).
  unfold common_values.
  rewrite Hcommon_values_aux_app.
  simpl.
  destruct (in_dec Z.eq_dec (Znth i input_l1 0)
            (common_values_aux nil (sublist 0 i input_l1) input_l2)) as [Hin | Hnin].
  - reflexivity.
  - contradiction.
Qed.

Lemma proof_of_p058_common_return_wit_1 : p058_common_return_wit_1.
Proof.
  assert (Hcommon_values_aux_spec :
    forall seen rest l2,
      NoDup seen ->
      (forall x, In x seen -> In x l2) ->
      NoDup (common_values_aux seen rest l2) /\
      (forall x, In x (common_values_aux seen rest l2) <-> In x seen \/ (In x rest /\ In x l2))).
  {
    intros seen rest.
    revert seen.
    induction rest as [| a rest IH]; intros seen l2 Hnodup Hseen.
    - simpl.
      split; [exact Hnodup |].
      intro x; split; intro Hin.
      + left; exact Hin.
      + destruct Hin as [Hin | [Hin _]].
        * exact Hin.
        * contradiction.
    - simpl.
      destruct (in_dec Z.eq_dec a seen) as [Ha_seen | Ha_not_seen].
      + assert (Ha_l2 : In a l2) by (apply Hseen; exact Ha_seen).
        destruct (IH seen l2 Hnodup Hseen) as [Hndup Hiff].
        split; [exact Hndup |].
        intro x; rewrite Hiff; split; intro Hin.
        * destruct Hin as [Hin | [Hin_rest Hin_l2]].
          -- left; exact Hin.
          -- right. split; [right; exact Hin_rest | exact Hin_l2].
        * destruct Hin as [Hin_seen | [[Hx | Hin_rest] Hin_l2]].
          -- left; exact Hin_seen.
          -- subst x. left. exact Ha_seen.
          -- right. split; [exact Hin_rest | exact Hin_l2].
      + destruct (in_dec Z.eq_dec a l2) as [Ha_l2 | Ha_not_l2].
        * assert (Hnodup_seen : NoDup (seen ++ a :: nil)).
          {
            apply NoDup_app.
            - exact Hnodup.
            - constructor; [intro Hin; inversion Hin | constructor].
            - intros x Hin1 Hin2.
              simpl in Hin2.
              destruct Hin2 as [Hx | []].
              subst x.
              contradiction.
          }
          assert (Hseen' : forall x, In x (seen ++ a :: nil) -> In x l2).
          {
            intros x Hin.
            rewrite in_app_iff in Hin.
            simpl in Hin.
            destruct Hin as [Hin | [Hx | []]].
            - apply Hseen; exact Hin.
            - subst x. exact Ha_l2.
          }
          destruct (IH (seen ++ a :: nil) l2 Hnodup_seen Hseen') as [Hndup Hiff].
          split; [exact Hndup |].
          intro x; rewrite Hiff; split; intro Hin.
          {
            destruct Hin as [Hin | [Hin_rest Hin_l2]].
            - apply in_app_or in Hin.
              destruct Hin as [Hin_seen | Hin_a].
              + left. exact Hin_seen.
              + simpl in Hin_a.
                destruct Hin_a as [Hx | []].
                subst x.
                right. split; [left; reflexivity | exact Ha_l2].
            - right. split; [right; exact Hin_rest | exact Hin_l2].
          }
          {
            destruct Hin as [Hin_seen | [[Hx | Hin_rest] Hin_l2]].
            - left. apply in_or_app. left. exact Hin_seen.
            - left. apply in_or_app. right. simpl. left. exact Hx.
            - right. split; [exact Hin_rest | exact Hin_l2].
          }
        * destruct (IH seen l2 Hnodup Hseen) as [Hndup Hiff].
          split; [exact Hndup |].
          intro x; rewrite Hiff; split; intro Hin.
          -- destruct Hin as [Hin | [Hin_rest Hin_l2]].
              ++ left; exact Hin.
              ++ right. split; [right; exact Hin_rest | exact Hin_l2].
          -- destruct Hin as [Hin_seen | [[Hx | Hin_rest] Hin_l2]].
              ++ left; exact Hin_seen.
              ++ subst x. contradiction.
              ++ right. split; [exact Hin_rest | exact Hin_l2].
  }
  assert (Hcommon_values_spec :
    forall l1 l2 x,
      In x (common_values l1 l2) <-> In x l1 /\ In x l2).
  {
    intros l1 l2 x.
    unfold common_values.
    destruct (Hcommon_values_aux_spec nil l1 l2) as [_ Hiff].
    - constructor.
    - intros y Hin. contradiction.
    - rewrite Hiff.
      split; intro Hin.
      + destruct Hin as [Hin | Hin].
        * contradiction.
        * exact Hin.
      + right. exact Hin.
  }
  assert (Hcommon_values_nodup :
    forall l1 l2, NoDup (common_values l1 l2)).
  {
    intros l1 l2.
    unfold common_values.
    destruct (Hcommon_values_aux_spec nil l1 l2) as [Hndup _].
    - constructor.
    - intros y Hin. contradiction.
    - exact Hndup.
  }
  pre_process.
  Exists sorted_full_l.
  Exists sorted_l.
  Exists output_size_2.
  Exists data_2.
  entailer!.
  - lazymatch goal with
    | H : common_first_loop input_l1 input_l2 i output_l_2 |- _ =>
        unfold common_first_loop in H;
        destruct H as [_ H]
    end.
    assert (Hi : i = l1_size_pre) by lia.
    subst i.
    lazymatch goal with
    | Hloop : output_l_2 = common_values (sublist 0 l1_size_pre input_l1) input_l2,
      Hlen_input : l1_size_pre = Zlength input_l1 |- _ =>
        rewrite (sublist_self input_l1 l1_size_pre) in Hloop by exact Hlen_input
    end.
    unfold problem_58_spec.
    split.
    + intro x.
      split; intro Hin.
      * lazymatch goal with
        | Hperm : Permutation output_l_2 sorted_l,
          Hloop : output_l_2 = _ |- _ =>
            eapply Permutation_in in Hin;
            [| exact (Permutation_sym Hperm)];
            rewrite Hloop in Hin;
            apply Hcommon_values_spec in Hin;
            exact Hin
        end.
      * lazymatch goal with
        | Hperm : Permutation output_l_2 sorted_l,
          Hloop : output_l_2 = _ |- _ =>
            apply Hcommon_values_spec in Hin;
            rewrite <- Hloop in Hin;
            eapply Permutation_in in Hin;
            [| exact Hperm];
            exact Hin
        end.
    + split.
      * lazymatch goal with
        | Hsorted : sorted_int_list_by 1 sorted_l |- _ =>
            unfold sorted_int_list_by in Hsorted;
            simpl in Hsorted;
            exact Hsorted
        end.
      * lazymatch goal with
        | Hperm : Permutation output_l_2 sorted_l,
          Hloop : output_l_2 = _ |- _ =>
            apply (Permutation_NoDup Hperm);
            rewrite Hloop;
            apply Hcommon_values_nodup
        end.
Qed.
