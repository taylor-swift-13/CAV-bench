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
From SimpleC.EE.CAV.verify_20260703_06492829179_p034_unique Require Import p034_unique_goal.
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
  change (sublist 0 0 l) with (@nil Z).
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold list_not_contains.
      simpl.
      tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  repeat match goal with
  | Htmp : context [i - 0] |- _ => replace (i - 0) with i in Htmp by lia
  end.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold list_not_contains in *.
      intro Hin.
      rewrite (sublist_split 0 (i + 1) i l) in Hin by lia.
      rewrite (sublist_single 0 i l) in Hin by lia.
      rewrite in_app_iff in Hin.
      simpl in Hin.
      destruct Hin as [Hin | [Hin | Hin]].
      * match goal with
        | Hnot : ~ In x_pre (sublist 0 i l) |- False => apply Hnot; exact Hin
        end.
      * congruence.
      * contradiction.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  right.
  unfold andp, coq_prop in *.
  repeat split; try reflexivity; try assumption.
  assert (Hi : i = n_pre) by lia.
  subst i.
  unfold list_not_contains in *.
  assert (Hsub : sublist 0 n_pre l = l) by (apply sublist_self; lia).
  rewrite Hsub in H5.
  exact H5.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  repeat match goal with
  | Htmp : context [i - 0] |- _ => replace (i - 0) with i in Htmp by lia
  end.
  left.
  unfold andp, coq_prop in *.
  repeat split; try reflexivity; try assumption; try congruence.
  unfold list_contains.
  assert (Hin_single : In x_pre (sublist i (i + 1) l)).
  { rewrite (sublist_single 0 i l) by lia.
    simpl.
    left.
    rewrite <- H.
    reflexivity. }
  assert (Hin_prefix_i : In x_pre (sublist 0 (i + 1) l)).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite in_app_iff.
    right.
    exact Hin_single. }
  assert (Hin_prefix : In x_pre (sublist 0 n_pre l)).
  { rewrite (sublist_split 0 n_pre (i + 1) l) by lia.
    rewrite in_app_iff.
    left.
    exact Hin_prefix_i. }
  rewrite (sublist_self l n_pre) in Hin_prefix by lia.
  exact Hin_prefix.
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
  - split_pures.
    all: try solve [dump_pre_spatial; lia
                   | dump_pre_spatial; reflexivity
                   | dump_pre_spatial; exact H0
                   | dump_pre_spatial; exact H
                   | dump_pre_spatial; exact H4].
    dump_pre_spatial.
    unfold unique_first_loop, seen_values.
    simpl.
    split.
    * lia.
    * reflexivity.
Qed. 

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hseen_values_aux_snoc :
    forall (seen prefix : list Z) (x : Z),
      seen_values_aux seen (prefix ++ x :: nil) =
      if List.in_dec Z.eq_dec x (seen_values_aux seen prefix)
      then seen_values_aux seen prefix
      else seen_values_aux seen prefix ++ x :: nil).
  {
    intros seen prefix.
    revert seen.
    induction prefix as [|a prefix IH]; intros seen x; simpl.
    - destruct (List.in_dec Z.eq_dec x seen); reflexivity.
    - destruct (List.in_dec Z.eq_dec a seen).
      + apply IH.
      + apply IH.
  }
  Exists (output_l_2 ++ Znth i input_l 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures.
    all: try solve [dump_pre_spatial; lia
                   | dump_pre_spatial; exact H7
                   | dump_pre_spatial; exact H8
                   | dump_pre_spatial; exact H9].
    + dump_pre_spatial.
      rewrite Zlength_app.
      rewrite Zlength_cons.
      rewrite Zlength_nil.
      lia.
    + dump_pre_spatial.
      unfold unique_first_loop in H15.
      destruct H15 as [Hloop_bounds Hloop_eq].
      unfold seen_values in Hloop_eq.
      split.
      * lia.
      * rewrite Hloop_eq.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        unfold seen_values.
        rewrite Hseen_values_aux_snoc.
        destruct (List.in_dec Z.eq_dec (Znth i input_l 0) (seen_values_aux (@nil Z) (sublist 0 i input_l))) as [Hin | Hnot].
        -- rewrite <- Hloop_eq in Hin.
           unfold list_not_contains in H1.
           exfalso.
           apply H1.
           exact Hin.
        -- rewrite <- Hloop_eq.
           reflexivity.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hseen_values_aux_snoc :
    forall (seen prefix : list Z) (x : Z),
      seen_values_aux seen (prefix ++ x :: nil) =
      if List.in_dec Z.eq_dec x (seen_values_aux seen prefix)
      then seen_values_aux seen prefix
      else seen_values_aux seen prefix ++ x :: nil).
  {
    intros seen prefix.
    revert seen.
    induction prefix as [|a prefix IH]; intros seen x; simpl.
    - destruct (List.in_dec Z.eq_dec x seen); reflexivity.
    - destruct (List.in_dec Z.eq_dec a seen).
      + apply IH.
      + apply IH.
  }
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg data output_size l_size_pre).
  - split_pures.
    all: try solve [dump_pre_spatial; lia
                   | dump_pre_spatial; exact H7
                   | dump_pre_spatial; exact H8
                   | dump_pre_spatial; exact H9
                   | dump_pre_spatial; exact H2].
    dump_pre_spatial.
    unfold unique_first_loop in H15.
    destruct H15 as [Hloop_bounds Hloop_eq].
    unfold seen_values in Hloop_eq.
    split.
    * lia.
    * rewrite Hloop_eq.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      unfold seen_values.
      rewrite Hseen_values_aux_snoc.
      destruct (List.in_dec Z.eq_dec (Znth i input_l 0) (seen_values_aux (@nil Z) (sublist 0 i input_l))) as [Hin | Hnot].
      -- reflexivity.
      -- rewrite <- Hloop_eq in Hnot.
         unfold list_contains in H1.
         exfalso.
         apply Hnot.
         exact H1.
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l.
  Exists sorted_l.
  Exists output_size_2.
  Exists data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 l_size_pre sorted_full_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    all: try solve [dump_pre_spatial; lia
                   | dump_pre_spatial; exact H9
                   | dump_pre_spatial; exact H10
                   | dump_pre_spatial; exact H
                   | dump_pre_spatial; exact H0
                   | dump_pre_spatial; exact H1].
    dump_pre_spatial.
    unfold problem_34_spec.
    split.
    + unfold sorted_int_list_by in H2.
      simpl in H2.
      exact H2.
    + split.
      * assert (Hi : i = l_size_pre) by lia.
        subst i.
        unfold unique_first_loop in H16.
        destruct H16 as [_ Hloop_eq].
        assert (Hsub_input : sublist 0 l_size_pre input_l = input_l) by (apply sublist_self; lia).
        rewrite Hsub_input in Hloop_eq.
        assert (Hseen_values_aux_nodup :
          forall (seen rest : list Z), NoDup seen -> NoDup (seen_values_aux seen rest)).
        {
          intros seen rest.
          revert seen.
          induction rest as [|a rest IH]; intros seen Hnd; simpl.
          - exact Hnd.
          - destruct (List.in_dec Z.eq_dec a seen) as [Ha_seen | Ha_not_seen].
            + apply IH.
              exact Hnd.
            + assert (Hnd_app : NoDup (seen ++ a :: nil)).
              {
                apply NoDup_app.
                - exact Hnd.
                - simpl.
                  constructor.
                  * intros Ha.
                    inversion Ha.
                  * constructor.
                - intros x Hxin Hxsingle.
                  simpl in Hxsingle.
                  destruct Hxsingle as [Hxsingle | []].
                  subst x.
                  contradiction.
              }
              apply IH.
              exact Hnd_app.
        }
        assert (Hnodup_seen : NoDup (seen_values input_l)).
        {
          unfold seen_values.
          apply Hseen_values_aux_nodup.
          constructor.
        }
        rewrite <- Hloop_eq in Hnodup_seen.
        eapply Permutation_NoDup.
        -- exact H3.
        -- exact Hnodup_seen.
      * assert (Hi : i = l_size_pre) by lia.
        subst i.
        unfold unique_first_loop in H16.
        destruct H16 as [_ Hloop_eq].
        assert (Hsub_input : sublist 0 l_size_pre input_l = input_l) by (apply sublist_self; lia).
        rewrite Hsub_input in Hloop_eq.
        assert (Hseen_values_aux_in :
          forall (seen rest : list Z) (z : Z),
            In z (seen_values_aux seen rest) <-> In z seen \/ In z rest).
        {
          intros seen rest.
          revert seen.
          induction rest as [|a rest IH]; intros seen z; simpl.
          - tauto.
          - destruct (List.in_dec Z.eq_dec a seen) as [Ha_seen | Ha_not_seen].
            + rewrite IH.
              split; intro Hz.
              * tauto.
              * destruct Hz as [Hz | [Hz | Hz]].
                -- left; exact Hz.
                -- subst z.
                   left.
                   exact Ha_seen.
                -- right; exact Hz.
            + rewrite IH.
              split; intro Hz.
              * destruct Hz as [Hz | Hz].
                -- apply in_app_iff in Hz.
                   destruct Hz as [Hz | Hz].
                   ++ left; exact Hz.
                   ++ simpl in Hz.
                      destruct Hz as [Hz | []].
                      subst a.
                      right; left; reflexivity.
                -- right; right; exact Hz.
              * destruct Hz as [Hz | [Hz | Hz]].
                -- left.
                   apply in_app_iff.
                   left; exact Hz.
                -- left.
                   apply in_app_iff.
                   right.
                   simpl.
                   left; exact Hz.
                -- right; exact Hz.
        }
        assert (Hseen_values_in_iff :
          forall z : Z, In z (seen_values input_l) <-> In z input_l).
        {
          intro z.
          unfold seen_values.
          rewrite Hseen_values_aux_in.
          simpl.
          tauto.
        }
        intro z.
        split; intro Hz.
        -- assert (Hin_output_l_2 : In z output_l_2).
           {
             rewrite Hloop_eq.
             apply (proj2 (Hseen_values_in_iff z)).
             exact Hz.
           }
           eapply Permutation_in.
           ++ exact H3.
           ++ exact Hin_output_l_2.
        -- assert (Hin_output_l_2 : In z output_l_2).
           {
             eapply Permutation_in.
             - apply Permutation_sym.
               exact H3.
             - exact Hz.
           }
           rewrite Hloop_eq in Hin_output_l_2.
           apply (proj1 (Hseen_values_in_iff z)).
           exact Hin_output_l_2.
Qed.
