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
From SimpleC.EE.CAV.verify_20260704_20374717354_p069_search Require Import p069_search_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p069_search.
Local Open Scope sac.

Lemma proof_of_p069_search_safety_wit_14 : p069_search_safety_wit_14.
Proof. Admitted.

Lemma proof_of_p069_search_entail_wit_1 : p069_search_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 lst_size_pre).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval lst_size_pre).
  Exists nil.
  Exists nil.
  rewrite (IntArray.seg_empty retval 0 0).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.undef_seg retval 0 lst_size_pre).
    cancel (IntArray.undef_seg retval_2 0 lst_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; simpl; auto; try lia; try reflexivity).
    unfold search_outer_state_69, prefix_69, search_prefix_69.
    simpl.
    repeat split; auto.
    all: lia.
Qed.

Lemma proof_of_p069_search_entail_wit_2 : p069_search_entail_wit_2.
Proof.
  pre_process.
  Exists cnts_l_2.
  Exists vals_l_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.seg vals 0 freq_size vals_l_2).
    cancel (IntArray.undef_seg vals freq_size lst_size_pre).
    cancel (IntArray.seg cnts 0 freq_size cnts_l_2).
    cancel (IntArray.undef_seg cnts freq_size lst_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; simpl; auto; try lia; try reflexivity).
    unfold search_inner_state_69.
    unfold search_outer_state_69 in H16.
    destruct H16 as [Hrange [Hvals [Hcnts Hmax]]].
    subst vals_l_2 cnts_l_2 max.
    simpl.
    repeat split; auto; try lia.
Qed.

Lemma proof_of_p069_search_entail_wit_3_1 : p069_search_entail_wit_3_1.
Proof. Admitted.

Lemma proof_of_p069_search_entail_wit_3_2 : p069_search_entail_wit_3_2.
Proof. Admitted.

Lemma proof_of_p069_search_entail_wit_3_3 : p069_search_entail_wit_3_3.
Proof. Admitted.

Lemma proof_of_p069_search_entail_wit_4 : p069_search_entail_wit_4.
Proof. Admitted.

Lemma proof_of_p069_search_entail_wit_5_1 : p069_search_entail_wit_5_1.
Proof. Admitted.

Lemma proof_of_p069_search_entail_wit_5_2 : p069_search_entail_wit_5_2.
Proof.
  pre_process.
  Left.
  Exists cnts_l_3.
  Exists vals_l_3.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.seg vals 0 freq_size vals_l_3).
    cancel (IntArray.undef_seg vals freq_size lst_size_pre).
    cancel (IntArray.seg cnts 0 freq_size cnts_l_3).
    cancel (IntArray.undef_seg cnts freq_size lst_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; simpl; auto; try lia; try reflexivity).
Qed.

Lemma proof_of_p069_search_entail_wit_6 : p069_search_entail_wit_6.
Proof.
  pre_process.
  assert (Hseen_len :
    forall seen rest,
      Zlength (seen_values_aux_69 seen rest) <= Zlength seen + Zlength rest).
  {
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
  }
  subst has.
  Exists vals_l_2.
  Exists cnts_l_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.seg vals 0 freq_size vals_l_2).
    cancel (IntArray.undef_seg vals freq_size lst_size_pre).
    cancel (IntArray.seg cnts 0 freq_size cnts_l_2).
    cancel (IntArray.undef_seg cnts freq_size lst_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; simpl; auto; try lia; try reflexivity).
    pose proof H18 as Hstate.
    unfold search_inner_to_outer_69 in Hstate.
    simpl in Hstate.
    unfold search_inner_state_69 in Hstate.
    simpl in Hstate.
    destruct Hstate as [_ [_ [Hvals _]]].
    assert (Hlen_seen :
      Zlength (seen_values_69 (prefix_69 input_l i)) <= Zlength (prefix_69 input_l i)).
    {
      unfold seen_values_69.
      specialize (Hseen_len nil (prefix_69 input_l i)).
      rewrite Zlength_nil in Hseen_len.
      exact Hseen_len.
    }
    unfold prefix_69 in Hlen_seen.
    rewrite Zlength_sublist in Hlen_seen by lia.
    unfold prefix_69 in Hvals.
    assert (Hfreq_le_i : freq_size <= i).
    {
      rewrite H13.
      rewrite Hvals.
      replace (i - 0) with i in Hlen_seen by lia.
      exact Hlen_seen.
    }
    lia.
Qed.

Lemma proof_of_p069_search_entail_wit_7 : p069_search_entail_wit_7.
Proof.
  pre_process.
  prop_apply (IntArray.seg_Zlength vals 0 (freq_size + 1) (vals_l_2 ++ current :: nil)).
  Intros_p Hvals_len.
  subst has.
  Exists (vals_l_2 ++ current :: nil).
  Exists cnts_l_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.seg vals 0 (freq_size + 1) (vals_l_2 ++ current :: nil)).
    cancel (IntArray.undef_seg vals (freq_size + 1) lst_size_pre).
    cancel (IntArray.seg cnts 0 freq_size cnts_l_2).
    cancel (IntArray.undef_seg cnts freq_size lst_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; simpl; auto; try lia; try reflexivity).
    unfold search_after_val_write_69.
    exists vals_l_2, cnts_l_2.
    split; [exact H6 |].
    split.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil in Hvals_len.
      lia.
    + split; [reflexivity |].
      split; [reflexivity |].
      unfold search_inner_to_outer_69 in H15.
      simpl in H15.
      exact H15.
Qed.

Lemma proof_of_p069_search_entail_wit_8_1 : p069_search_entail_wit_8_1.
Proof. Admitted.

Lemma proof_of_p069_search_entail_wit_8_2 : p069_search_entail_wit_8_2.
Proof. Admitted.

Lemma proof_of_p069_search_entail_wit_8_3 : p069_search_entail_wit_8_3.
Proof. Admitted.

Lemma proof_of_p069_search_entail_wit_8_4 : p069_search_entail_wit_8_4.
Proof.
  pre_process.
  assert (Hhas : has = 1) by lia.
  subst has.
  Exists cnts_l_2.
  Exists vals_l_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.seg vals 0 freq_size vals_l_2).
    cancel (IntArray.undef_seg vals freq_size lst_size_pre).
    cancel (IntArray.seg cnts 0 freq_size cnts_l_2).
    cancel (IntArray.undef_seg cnts freq_size lst_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; simpl; auto; try lia; try reflexivity).
Qed.

Lemma proof_of_p069_search_entail_wit_8_5 : p069_search_entail_wit_8_5.
Proof.
  pre_process.
  assert (Hhas : has = 1) by lia.
  subst has.
  Exists cnts_l_2.
  Exists vals_l_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.seg vals 0 freq_size vals_l_2).
    cancel (IntArray.undef_seg vals freq_size lst_size_pre).
    cancel (IntArray.seg cnts 0 freq_size cnts_l_2).
    cancel (IntArray.undef_seg cnts freq_size lst_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; simpl; auto; try lia; try reflexivity).
Qed.

Lemma proof_of_p069_search_return_wit_1 : p069_search_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_69_spec.
    unfold search_outer_state_69 in H16.
    destruct H16 as [_ [_ [_ Hmax]]].
    rewrite Hmax.
    unfold search_prefix_69, prefix_69.
    rewrite H4.
    rewrite (sublist_self input_l (Zlength input_l)) by reflexivity.
    reflexivity.
Qed.

Lemma proof_of_p069_search_partial_solve_wit_14_pure : p069_search_partial_solve_wit_14_pure.
Proof.
  pre_process.
  split_pures.
  all: try (dump_pre_spatial; simpl; auto; try lia; try reflexivity).
  unfold search_outer_state_69 in H16.
  destruct H16 as [_ [_ [Hcnts _]]].
  rewrite Hcnts.
  unfold counts_for_values_69.
  repeat rewrite Zlength_correct.
  rewrite map_length.
  rewrite Zlength_correct in H14.
  rewrite <- H14.
  reflexivity.
Qed.
