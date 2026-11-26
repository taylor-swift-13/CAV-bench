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
From SimpleC.EE.CAV.verify_20260627_10165917557_p007_filter_by_substring Require Import p007_filter_by_substring_goal.
From SimpleC.EE.CAV.verify_20260627_10165917557_p007_filter_by_substring Require Import p007_filter_by_substring_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p007_filter_by_substring.
Local Open Scope sac.

Lemma proof_of_filter_by_substring_entail_wit_1 : filter_by_substring_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil (@list Z)).
  unfold store_string.
  sep_apply PtrArray.undef_full_to_undef_seg.
  unfold PtrArray.seg.
  simpl.
  entailer!.
  all: try split_pures.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try (rewrite Zlength_nil; reflexivity).
  all: try (apply filter_substring_state_7_initial).
Qed.

Lemma proof_of_filter_by_substring_entail_wit_2 : filter_by_substring_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    Exists (output_ptrs_2).
    Exists (output_rows_2).
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    entailer!.
    all: try split_pures.
    all: try dump_pre_spatial.
    all: try assumption.
  all: try lia.
Qed.

Lemma proof_of_filter_by_substring_entail_wit_3 : filter_by_substring_entail_wit_3.
Proof.
  pre_process.
  Exists (output_ptrs_2).
  Exists (output_rows_2).
  prop_apply valid_store_ptr.
  assert (Hrow := rows_well_formed_7_row rows strings_size_pre i PreH3 (conj PreH1 PreH2)).
  destruct Hrow as [Hroweq [Hvalid [Hslen Hlen2]]].
  unfold store_string.
  rewrite <- Hlen2.
  rewrite <- Hroweq.
  entailer!.
  all: try split_pures.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try exact Hvalid.
  all: try exact Hslen.
Qed.

Lemma proof_of_filter_by_substring_entail_wit_4_1 : filter_by_substring_entail_wit_4_1.
Proof.
  pre_process.
  Exists (app output_ptrs_2 (cons row_ptr nil)).
  Exists (app output_rows_2 (cons (Znth i rows nil) nil)).
  assert (Hrow := rows_well_formed_7_row rows strings_size_pre i PreH7 (conj PreH5 PreH6)).
  destruct Hrow as [Hroweq [Hvalid [_ Hlen2]]].
  prop_apply valid_store_ptr.
  Intros_p Hvs.
  destruct Hvs as [_ [Hge0 _]].
  unfold store_string in *.
  rewrite <- Hlen2.
  rewrite <- Hroweq.
  entailer!.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  all: try split_pures.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH14; lia).
  all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH15; lia).
  all: try (match goal with |- 0 <= retval =>
       pose proof PreH2 as H2; destruct H2 as [[j [Hsubat [_ [Hret_eq _]]]] | [_ Hzero]];
       [ rewrite Hret_eq; pose proof Hsubat as [Hj _]; lia | rewrite Hzero; lia ] end).
  all: try (match goal with |- filter_substring_state_7 _ _ (i + 1) _ =>
       apply filter_substring_prefix_7_step_add with (out := output_rows_2);
       [ exact PreH17
       | destruct PreH7 as [Hlen _]; rewrite Hlen; split; assumption
       | apply strstr_result_contains_match_7; assumption ] end).
Qed.

Lemma proof_of_filter_by_substring_entail_wit_4_2 : filter_by_substring_entail_wit_4_2.
Proof.
  pre_process.
  Exists (output_ptrs_2).
  Exists (output_rows_2).
  assert (Hrow := rows_well_formed_7_row rows strings_size_pre i PreH7 (conj PreH5 PreH6)).
  destruct Hrow as [Hroweq [Hvalid [_ Hlen2]]].
  prop_apply valid_store_ptr.
  Intros_p Hvs.
  destruct Hvs as [_ [Hge0 _]].
  unfold store_string in *.
  rewrite <- Hlen2.
  rewrite <- Hroweq.
  entailer!.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  all: try split_pures.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH14; lia).
  all: try (match goal with |- 0 <= retval =>
       lia end).
  all: try (match goal with |- filter_substring_state_7 _ _ (i + 1) _ =>
       apply filter_substring_prefix_7_step_skip with (out := output_rows_2);
       [ exact PreH17
       | destruct PreH7 as [Hlen _]; rewrite Hlen; split; assumption
       | apply strstr_result_no_match_7; assumption ] end).
Qed.

Lemma proof_of_filter_by_substring_entail_wit_5 : filter_by_substring_entail_wit_5.
Proof.
  pre_process.
  Exists (output_ptrs_2).
  Exists (output_rows_2).
  entailer!.
  all: try split_pures.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try (apply problem_7_spec_z_of_filter_state;
       match goal with H : rows_well_formed_7 _ _ |- _ =>
       destruct H as [Hlen _];
       replace (Zlength rows) with strings_size_pre by (rewrite Hlen; reflexivity);
       split; [ lia | match goal with H : filter_substring_state_7 _ _ _ _ |- _ => exact H end ] end).
Qed.

Lemma proof_of_filter_by_substring_return_wit_1 : filter_by_substring_return_wit_1.
Proof.
  pre_process.
  Exists (data_2).
  Exists (output_ptrs_2).
  Exists (output_rows_2).
  Exists (output_size_2).
  entailer!.
  all: try split_pures.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
Qed.
