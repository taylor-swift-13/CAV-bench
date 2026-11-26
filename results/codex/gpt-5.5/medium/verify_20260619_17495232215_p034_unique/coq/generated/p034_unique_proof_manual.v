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
From SimpleC.EE.CAV.verify_20260619_17495232215_p034_unique Require Import p034_unique_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; unfold list_not_contains; simpl; auto; lia.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold list_contains.
    rewrite H3 in H0.
    rewrite Z.sub_0_r in H.
    rewrite <- H.
    unfold Znth at 1.
    assert (Hi_len : (Z.to_nat i < length l)%nat) by
      (rewrite Zlength_correct in H0; lia).
    rewrite (list_split_nth Z (Z.to_nat i) l 0 Hi_len) at 2.
    apply in_or_app.
    right; simpl; auto.
Qed.

Lemma proof_of_contains_entail_wit_3 : contains_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold list_not_contains in *.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Z.sub_0_r in H.
    intro Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    + contradiction.
    + simpl in Hin.
      destruct Hin as [Hin | Hin].
      * subst; contradiction.
      * contradiction.
Qed.

Lemma proof_of_contains_entail_wit_4 : contains_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; auto.
    replace i with n_pre in H5 by lia.
    rewrite H2 in H5.
    replace (sublist 0 (Zlength l) l) with l in H5 by
      (rewrite sublist_self; auto; lia).
    auto.
Qed.

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.undef_seg retval_2 0 l_size_pre).
  - split_pures; dump_pre_spatial;
      try solve [lia | auto | rewrite Zlength_nil; lia |
        unfold unique_first_loop, seen_values, sublist; simpl; split; [lia | reflexivity]].
Qed.

Lemma proof_of_p034_unique_entail_wit_3_1 : p034_unique_entail_wit_3_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ current :: nil).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ current :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) l_size_pre).
  - split_pures; dump_pre_spatial;
      try solve [lia | auto | rewrite Zlength_app, Zlength_cons, Zlength_nil; lia].
    assert (Hseen_last : forall acc rest x,
      seen_values_aux acc (rest ++ x :: nil) =
      if in_dec Z.eq_dec x (seen_values_aux acc rest)
      then seen_values_aux acc rest
      else seen_values_aux acc rest ++ x :: nil).
    { intros acc0 rest0.
      revert acc0.
      induction rest0 as [| y ys IH]; intros acc0 x; simpl.
      - destruct (in_dec Z.eq_dec x acc0); reflexivity.
      - destruct (in_dec Z.eq_dec y acc0); apply IH. }
    match goal with
    | Huf: unique_first_loop input_l i output_l_2 |- _ =>
        unfold unique_first_loop in Huf; destruct Huf as [Hrange Hout]
    end.
    unfold unique_first_loop.
    split; [lia |].
    unfold seen_values in *.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    match goal with
    | Hcur: current = Znth i input_l 0 |- _ => rewrite <- Hcur
    end.
    rewrite Hseen_last.
    rewrite <- Hout.
    unfold list_not_contains in *.
    destruct (in_dec Z.eq_dec current output_l_2) as [Hin | Hnotin].
    + contradiction.
    + reflexivity.
Qed.

Lemma proof_of_p034_unique_entail_wit_3_2 : p034_unique_entail_wit_3_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size l_size_pre).
  - split_pures; dump_pre_spatial; try solve [lia | auto].
    assert (Hseen_last : forall acc rest x,
      seen_values_aux acc (rest ++ x :: nil) =
      if in_dec Z.eq_dec x (seen_values_aux acc rest)
      then seen_values_aux acc rest
      else seen_values_aux acc rest ++ x :: nil).
    { intros acc0 rest0.
      revert acc0.
      induction rest0 as [| y ys IH]; intros acc0 x; simpl.
      - destruct (in_dec Z.eq_dec x acc0); reflexivity.
      - destruct (in_dec Z.eq_dec y acc0); apply IH. }
    match goal with
    | Huf: unique_first_loop input_l i output_l_2 |- _ =>
        unfold unique_first_loop in Huf; destruct Huf as [Hrange Hout]
    end.
    unfold unique_first_loop.
    split; [lia |].
    unfold seen_values in *.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    match goal with
    | Hcur: current = Znth i input_l 0 |- _ => rewrite <- Hcur
    end.
    rewrite Hseen_last.
    rewrite <- Hout.
    unfold list_contains in *.
    destruct (in_dec Z.eq_dec current output_l_2) as [Hin | Hnotin].
    + reflexivity.
    + contradiction.
Qed.

Lemma proof_of_p034_unique_entail_wit_4 : p034_unique_entail_wit_4.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size l_size_pre).
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold unique_first_loop in *.
    destruct H11 as [Hrange Hout].
    split; [lia |].
    replace i with l_size_pre in Hout by lia.
    exact Hout.
Qed.

Lemma proof_of_p034_unique_entail_wit_5 : p034_unique_entail_wit_5.
Proof.
  pre_process.
  Exists output_l_2 sorted_full_l_2 sorted_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.full data l_size_pre sorted_full_l_2).
  - split_pures; dump_pre_spatial; try solve [lia | auto].
    assert (Hseen_in : forall seen rest z,
      In z (seen_values_aux seen rest) <-> In z seen \/ In z rest).
    { intros seen rest.
      revert seen.
      induction rest as [| x xs IH]; intros seen z; simpl.
      - tauto.
      - destruct (in_dec Z.eq_dec x seen) as [Hin | Hnotin].
        + rewrite IH. simpl.
          split; intros Hcase.
          * destruct Hcase as [Hseen | Hxs]; [left; exact Hseen | right; right; exact Hxs].
          * destruct Hcase as [Hseen | [Hzx | Hxs]].
            -- left; exact Hseen.
            -- left; subst; exact Hin.
            -- right; exact Hxs.
        + rewrite IH. rewrite in_app_iff. simpl.
          split; intros Hcase.
          * destruct Hcase as [[Hseen | [Hzx | Hnil]] | Hxs].
            -- left; exact Hseen.
            -- right; left; exact Hzx.
            -- contradiction.
            -- right; right; exact Hxs.
          * destruct Hcase as [Hseen | [Hzx | Hxs]].
            -- left; left; exact Hseen.
            -- left; right; left; exact Hzx.
            -- right; exact Hxs. }
    assert (Hseen_nodup : forall seen rest,
      NoDup seen -> NoDup (seen_values_aux seen rest)).
    { intros seen rest.
      revert seen.
      induction rest as [| x xs IH]; intros seen Hnd; simpl.
      - exact Hnd.
      - destruct (in_dec Z.eq_dec x seen) as [Hin | Hnotin].
        + apply IH; exact Hnd.
        + apply IH.
          apply NoDup_app; auto.
          * constructor; auto; constructor.
          * intros a Ha Hb.
            simpl in Hb.
            destruct Hb as [Hb | Hb]; [subst; contradiction | contradiction]. }
    unfold problem_34_spec.
    split.
    + match goal with
      | Hs: sorted_int_list_by 1 sorted_l_2 |- _ =>
          unfold sorted_int_list_by in Hs; simpl in Hs; exact Hs
      end.
    + split.
      * match goal with
        | Huf: unique_first_loop input_l l_size_pre output_l_2 |- _ =>
            unfold unique_first_loop in Huf; destruct Huf as [_ Hout]
        end.
        eapply Permutation_NoDup.
        -- match goal with
           | Hp: Permutation output_l_2 sorted_l_2 |- _ => exact Hp
           end.
        -- rewrite Hout.
           unfold seen_values.
           rewrite (sublist_self input_l l_size_pre) by lia.
           apply Hseen_nodup.
           constructor.
      * intro z.
        match goal with
        | Huf: unique_first_loop input_l l_size_pre output_l_2 |- _ =>
            unfold unique_first_loop in Huf; destruct Huf as [_ Hout]
        end.
        assert (Hmem_output : In z input_l <-> In z output_l_2).
        { rewrite Hout.
          unfold seen_values.
          rewrite (sublist_self input_l l_size_pre) by lia.
          specialize (Hseen_in (@nil Z) input_l z).
          simpl in Hseen_in.
          tauto. }
        split; intro Hin.
        -- match goal with
           | Hp: Permutation output_l_2 sorted_l_2 |- _ =>
               apply (Permutation_in z Hp)
           end.
           apply Hmem_output.
           exact Hin.
        -- apply Hmem_output.
           match goal with
           | Hp: Permutation output_l_2 sorted_l_2 |- _ =>
               apply (Permutation_in z (Permutation_sym Hp))
           end.
           exact Hin.
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l output_l_2 output_size_2 data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.full data_2 l_size_pre sorted_full_l).
  - split_pures; dump_pre_spatial; try solve [lia | auto].
Qed.
