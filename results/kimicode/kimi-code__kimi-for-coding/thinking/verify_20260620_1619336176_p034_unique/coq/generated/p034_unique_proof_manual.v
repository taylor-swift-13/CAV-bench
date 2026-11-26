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
From SimpleC.EE.CAV.verify_20260620_1619336176_p034_unique Require Import p034_unique_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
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
  Exists (@nil Z) l.
  split_pure_spatial.
  - rewrite IntArray.seg_empty; entailer!.
  - split_pures; dump_pre_spatial;
      try (unfold list_not_contains; simpl; intros Hnil; inversion Hnil);
      auto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  destruct l2_2 as [| h t] eqn:E.
  - exfalso.
    rewrite app_nil_r in H1.
    rewrite H1 in H5.
    rewrite <- H2 in H5.
    lia.
  - Exists l1_2 t.
    split_pure_spatial.
    + sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre l1_2 (h :: t)).
      * dump_pre_spatial; lia.
      * rewrite H1. cancel.
    + split_pures.
      * dump_pre_spatial.
        rewrite Z.sub_diag in H; unfold Znth in H; simpl in H; subst h.
        rewrite H1. reflexivity.
      * dump_pre_spatial; auto.
      * dump_pre_spatial; auto.
      * dump_pre_spatial; auto.
      * dump_pre_spatial; auto.
Qed.

Lemma proof_of_contains_entail_wit_3 : contains_entail_wit_3.
Proof.
  pre_process.
  destruct l2_2 as [| h t] eqn:E.
  - exfalso.
    rewrite app_nil_r in H1.
    rewrite H1 in H5.
    rewrite <- H2 in H5.
    lia.
  - assert (Heq1: sublist 0 (i + 1) (l1_2 ++ h :: t) = l1_2 ++ h :: nil).
    { rewrite H2.
      replace (Zlength l1_2 + 1) with (Zlength l1_2 + 1) by reflexivity.
      rewrite (sublist_split 0 (Zlength l1_2 + 1) (Zlength l1_2) (l1_2 ++ h :: t));
        [ | pose proof (Zlength_nonneg l1_2); lia | rewrite Zlength_app, Zlength_cons; pose proof (Zlength_nonneg t); lia ].
      rewrite (sublist_app_exact1 l1_2 (h :: t)).
      rewrite (sublist_single 0 (Zlength l1_2) (l1_2 ++ h :: t))
        by (pose proof (Zlength_nonneg l1_2); pose proof (Zlength_nonneg (h :: t));
            rewrite Zlength_app, Zlength_cons; pose proof (Zlength_nonneg t); lia).
      rewrite (app_Znth2 0 l1_2 (h :: t) (Zlength l1_2)) by lia.
      rewrite Z.sub_diag.
      simpl. reflexivity. }
    assert (Heq2: sublist (i + 1) n_pre (l1_2 ++ h :: t) = t).
    { rewrite H2.
      replace (Zlength l1_2 + 1) with (Zlength l1_2 + 1) by reflexivity.
      rewrite H5, H1.
      rewrite (sublist_split_app_r (Zlength l1_2 + 1) (Zlength (l1_2 ++ h :: t)) (Zlength l1_2) l1_2 (h :: t));
        [ | reflexivity | rewrite Zlength_app, Zlength_cons; pose proof (Zlength_nonneg t); lia ].
      replace (Zlength l1_2 + 1 - Zlength l1_2) with 1 by lia.
      replace (Zlength (l1_2 ++ h :: t) - Zlength l1_2) with (Zlength (h :: t))
        by (rewrite Zlength_app, Zlength_cons; pose proof (Zlength_nonneg t); lia).
      rewrite (sublist_cons2 1 (Zlength (h :: t)) h t)
        by (rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia).
      replace (Zlength (h :: t) - 1) with (Zlength t)
        by (rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia).
      replace (1 - 1) with 0 by lia.
      rewrite (sublist_self t) by reflexivity.
      reflexivity. }
    Exists (l1_2 ++ h :: nil) t.
    split_pure_spatial.
    + sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre l1_2 (h :: t)).
      * dump_pre_spatial; lia.
      * sep_apply_l_atomic (IntArray.seg_split_to_seg a_pre 0 (i + 1) n_pre (l1_2 ++ h :: t)).
        -- dump_pre_spatial.
           rewrite H2, H5, H1, Zlength_app, Zlength_cons.
           pose proof (Zlength_nonneg t).
           lia.
        -- replace (i + 1 - 0) with (i + 1) by lia.
           replace (n_pre - 0) with n_pre by lia.
           rewrite Heq1, Heq2.
           cancel.
    + split_pures.
      * dump_pre_spatial.
        rewrite H1. rewrite <- app_assoc. reflexivity.
      * dump_pre_spatial.
        rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial.
        rewrite H2, H5, H1, Zlength_app, Zlength_cons. pose proof (Zlength_nonneg t). lia.
      * dump_pre_spatial. auto.
      * dump_pre_spatial.
        unfold list_not_contains; intros Hin.
        apply in_app_iff in Hin as [Hin | Hin]; auto.
        destruct Hin as [Hin | Hin]; try inversion Hin.
        rewrite Z.sub_diag in H.
        rewrite Znth0_cons in H.
        subst. contradiction.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre l1 l2).
    + dump_pre_spatial; lia.
    + rewrite H0. cancel.
  - split_pures; dump_pre_spatial; auto.
    assert (Hl2 : l2 = nil).
    { assert (Hlen : Zlength l2 = 0).
      { rewrite H0, Zlength_app in H4.
        rewrite <- H1 in H4.
        pose proof (Zlength_nonneg l2). lia. }
      destruct l2; [ reflexivity | rewrite Zlength_cons in Hlen; pose proof (Zlength_nonneg l2); lia ]. }
    rewrite Hl2 in H0. rewrite app_nil_r in H0.
    assert (Hl : l = l1) by (symmetry; auto).
    unfold list_not_contains; intros Hin.
    apply H5. exact (eq_ind l (fun ll => In x_pre ll) Hin l1 Hl).
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    * dump_pre_spatial. lia.
    * dump_pre_spatial.
      unfold list_contains.
      assert (Hin : In x_pre (l1 ++ x_pre :: l2)) by (apply in_app_iff; right; apply in_eq).
      exact (eq_ind_r (fun ll => In x_pre ll) Hin H).
    * dump_pre_spatial. auto.
Qed.

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
    rewrite IntArray.seg_empty. entailer!.
  - split_pures.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. auto.
    * dump_pre_spatial.
      unfold unique_first_loop; simpl; split; [lia | reflexivity].
Qed.

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength. Intros.
  Exists (app output_l_2 (Znth i input_l 0 :: nil)).
  split_pure_spatial.
  - cancel; entailer!.
  - split_pures.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    * dump_pre_spatial.
      unfold unique_first_loop in *.
      split; [lia |].
      destruct H9 as [Hb H9].
      rewrite H9.
      rewrite sublist_extend by lia.
      unfold seen_values, seen_values_aux.
      rewrite in_dec_spec.
      -- reflexivity.
      -- apply H1.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel; entailer!.
  - split_pures.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. lia.
    * dump_pre_spatial. auto.
    * dump_pre_spatial.
      unfold unique_first_loop in *.
      split; [lia |].
      destruct H9 as [Hb H9].
      rewrite H9.
      rewrite sublist_extend by lia.
      unfold seen_values, seen_values_aux.
      rewrite in_dec_spec_neg.
      -- reflexivity.
      -- apply H1.
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold problem_34_spec.
    unfold unique_first_loop in H8.
    destruct H8 as [_ H8].
    rewrite H8 in H4.
    unfold seen_values in H4.
    split; [auto | split].
    + admit.
    + intros z; split; intro Hz.
      * admit.
      * admit.
Qed.
