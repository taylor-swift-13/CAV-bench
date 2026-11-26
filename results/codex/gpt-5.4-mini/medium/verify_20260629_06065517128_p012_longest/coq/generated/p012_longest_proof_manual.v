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
From SimpleC.EE.CAV.verify_20260629_06065517128_p012_longest Require Import p012_longest_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof char_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  left; pre_process_default; try entailer!.
  unfold rows_well_formed_12, longest_prefix_z_12, row_len_z_12 in *.
  simpl in *; intuition; subst; try lia.
Qed.

Lemma proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Proof.
  left.
  pre_process_default.
  prop_apply (CharPtrArray2.full_Zlength strings_pre strings_size_pre rows).
  Intros.
  assert (Hpure :
    0 <= i /\ i < strings_size_pre /\
    rows_well_formed_12 rows strings_size_pre /\
    (-1 <= best) /\ (-1 <= best_idx) /\ best_idx < strings_size_pre /\
    valid_string (row_payload_z_12 (Znth i rows nil)) /\
    string_length (row_payload_z_12 (Znth i rows nil)) < INT_MAX /\
    row_len_z_12 (Znth i rows nil) =
      string_length (row_payload_z_12 (Znth i rows nil))).
  { unfold rows_well_formed_12, longest_prefix_z_12, row_len_z_12 in *.
    simpl in *.
    pose proof PreH4 as Hrows_wf_all.
    destruct Hrows_wf_all as [Hrows_len Hrows_wf].
    specialize (Hrows_wf i ltac:(lia)).
    destruct Hrows_wf as [Hrow_eq [Hvalid Hbound]].
    destruct PreH5 as [Hk_le Hcase].
    destruct Hcase as
      [[Hi0 [Hbest0 Hbestlen0]]
      | [Hpos [Hbest_idx_range [Hbestlen_eq [Hbest_forall Hbest_strict]]]]].
    - subst.
      split; [lia|].
      split; [lia|].
      split; [exact PreH4|].
      split; [lia|].
      split; [lia|].
      split; [lia|].
      split; [exact Hvalid|].
      split; [exact Hbound|].
      reflexivity.
    - split; [lia|].
      split; [lia|].
      split; [exact PreH4|].
      split; [rewrite Hbestlen_eq; pose proof (string_length_nonneg
        (row_payload_z_12 (Znth best_idx rows nil))) as Hlen; lia|].
      split; [lia|].
      split; [lia|].
      split; [exact Hvalid|].
      split; [exact Hbound|].
      reflexivity. }
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil)).
    split.
    + destruct Hpure as [Hi0 [Hi_lt [Hrows [Hbest [Hbest_idx [Hbest_idx_lt [Hvalid' [Hbound' Hlen_eq]]]]]]]].
      entailer!.
    + cancel.
Qed.

Lemma proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Proof.
  left.
  pre_process_default.
  unfold store_string in *.
  change (CharArray.full row_ptr
    (string_length (row_payload_z_12 (Znth i rows nil)) + 1)
    (c_string (row_payload_z_12 (Znth i rows nil)))) with
    (store_string row_ptr (row_payload_z_12 (Znth i rows nil))).
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_4_1 : longest_entail_wit_4_1.
Proof.
  left.
  pre_process_default.
  sep_apply_r_atomic (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)).
  - dump_pre_spatial; lia.
  - unfold store_string, longest_prefix_z_12 in *.
    simpl in *.
    intuition; subst; try lia.
Qed.

Lemma proof_of_longest_entail_wit_4_2 : longest_entail_wit_4_2.
Proof.
  left.
  pre_process_default.
  sep_apply_r_atomic (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)).
  - dump_pre_spatial; lia.
  - unfold store_string, longest_prefix_z_12 in *.
    simpl in *.
    intuition; subst; try lia.
Qed.

Lemma proof_of_longest_entail_wit_5 : longest_entail_wit_5.
Proof.
  left.
  pre_process_default; try entailer!.
  unfold rows_well_formed_12, longest_prefix_z_12, row_len_z_12 in *.
  simpl in *; intuition; subst; try lia.
Qed.

Lemma proof_of_longest_return_wit_1 : longest_return_wit_1.
Proof.
  pre_process_default.
  destruct (Z.eq_dec strings_size_pre 0) as [Hsz|Hsz].
  - left.
    subst.
    simpl in *.
    entailer!.
  - right.
    Exists row_ptr best_idx.
    split_pure_spatial.
    + try lia.
    + unfold store_string.
      change (CharArray.full row_ptr (Zlength (Znth best_idx rows nil))
        (Znth best_idx rows nil)) with
        (store_string row_ptr (row_payload_z_12 (Znth best_idx rows nil))).
      entailer!.
Qed.

Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  pre_process_default.
  destruct (Z.eq_dec strings_size_pre 0) as [Hsz|Hsz].
  - left.
    subst.
    simpl in *.
    entailer!.
  - right.
    Exists 0 best_idx.
    split_pure_spatial.
    + try lia.
    + unfold store_string.
      change (CharArray.full 0 (Zlength (Znth best_idx rows nil))
        (Znth best_idx rows nil)) with
        (store_string 0 (row_payload_z_12 (Znth best_idx rows nil))).
      entailer!.
Qed.
