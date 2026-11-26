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
From SimpleC.EE.CAV.proof_20260630_00084828580_p028_concatenate Require Import p028_concatenate_goal.
From SimpleC.EE.CAV.proof_20260630_00084828580_p028_concatenate Require Import p028_concatenate_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p028_concatenate.
Local Open Scope sac.

Lemma proof_of_concatenate_entail_wit_1_split_goal_1 : concatenate_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold total_prefix_state_28, concat_prefix_len_28, concat_prefix_payload_28,
    concat_rows_payload_28.
  simpl.
  entailer!.
  destruct PreH3 as [Hz _].
  lia.
Qed.

Lemma proof_of_concatenate_entail_wit_1 : concatenate_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - entailer!.
    unfold total_prefix_state_28, concat_prefix_len_28, concat_prefix_payload_28,
      concat_rows_payload_28.
    simpl.
    destruct PreH3 as [Hz _].
    lia.
Qed.

Lemma proof_of_concatenate_entail_wit_2_split_goal_1 : concatenate_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  destruct PreH13 as [_ Hrow].
  specialize (Hrow i ltac:(lia)).
  destruct Hrow as [Heq _].
  rewrite Heq.
  unfold c_string, row_payload_z_28, string_length.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  rewrite Zlength_correct.
  replace (Z.to_nat (Z.of_nat (length (firstn (Z.to_nat (Zlength (Znth i rows nil) - 1))
    (Znth i rows nil))) + 1 - 1))
    with (length (firstn (Z.to_nat (Zlength (Znth i rows nil) - 1)) (Znth i rows nil))) by lia.
  lia.
Qed.

Lemma proof_of_concatenate_entail_wit_2_split_goal_2 : concatenate_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  destruct PreH13 as [_ Hrow].
  specialize (Hrow i ltac:(lia)).
  destruct Hrow as [_ [_ [_ Hlen]]].
  exact Hlen.
Qed.

Lemma proof_of_concatenate_entail_wit_2_split_goal_3 : concatenate_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  destruct PreH13 as [_ Hrow].
  specialize (Hrow i ltac:(lia)).
  destruct Hrow as [_ [Hvalid _]].
  exact Hvalid.
Qed.

Lemma proof_of_concatenate_entail_wit_2_split_goal_spatial : concatenate_entail_wit_2_split_goal_spatial.
Proof.
  pre_process.
  destruct PreH13 as [_ Hrow].
  specialize (Hrow i ltac:(lia)).
  destruct Hrow as [Heq _].
  rewrite Heq.
  unfold store_string, c_string, row_payload_z_28, string_length.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  cancel.
Qed.

Lemma proof_of_concatenate_entail_wit_2 : concatenate_entail_wit_2.
Proof.
  pre_process.
  Exists row_ptr.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel (((strings_pre + i * sizeof(PTR))) # Ptr |-> row_ptr).
    cancel (store_string row_ptr (row_payload_z_28 (Znth i rows nil))).
  - entailer!.
    + apply proof_of_concatenate_entail_wit_2_split_goal_3.
    + apply proof_of_concatenate_entail_wit_2_split_goal_2.
    + apply proof_of_concatenate_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_concatenate_entail_wit_4_split_goal_1 : concatenate_entail_wit_4_split_goal_1.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_concatenate_entail_wit_4_split_goal_2 : concatenate_entail_wit_4_split_goal_2.
Proof.
  pre_process.
  destruct PreH13 as [_ Hrow].
  destruct PreH16 as [_ Htotal].
  specialize (Hrow i ltac:(lia)).
  destruct Hrow as [Heq [_ [_ Hlen]]].
  pose proof (PreH14 (i + 1) ltac:(lia)) as Hnext.
  subst retval.
  unfold total_prefix_state_28 in Htotal.
  unfold row_len_z_28.
  subst total.
  rewrite Heq in Hnext.
  unfold concat_prefix_len_28, concat_prefix_payload_28 in Hnext.
  unfold c_string, row_payload_z_28, string_length in *.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in *.
  lia.
Qed.

Lemma proof_of_concatenate_entail_wit_4_split_goal_3 : concatenate_entail_wit_4_split_goal_3.
Proof.
  pre_process.
  reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_4_split_goal_spatial : concatenate_entail_wit_4_split_goal_spatial.
Proof.
  pre_process.
  unfold store_string.
  cancel.
Qed.

Lemma proof_of_concatenate_entail_wit_4 : concatenate_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel (((strings_pre + i * sizeof(PTR))) # Ptr |-> row_ptr).
    unfold store_string.
    cancel.
  - entailer!.
    + apply proof_of_concatenate_entail_wit_4_split_goal_3.
    + apply proof_of_concatenate_entail_wit_4_split_goal_2.
    + apply proof_of_concatenate_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_concatenate_entail_wit_5_split_goal_1 : concatenate_entail_wit_5_split_goal_1.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_concatenate_entail_wit_5_split_goal_2 : concatenate_entail_wit_5_split_goal_2.
Proof.
  pre_process.
  destruct PreH14 as [_ Hrow].
  destruct PreH17 as [Hrange Htotal].
  specialize (Hrow i ltac:(lia)).
  destruct Hrow as [Heq _].
  unfold total_prefix_state_28.
  split.
  - destruct PreH14 as [Hz _].
    rewrite Hz.
    lia.
  - subst len0.
    split; [lia|].
    unfold concat_prefix_len_28, concat_prefix_payload_28, row_len_z_28.
    unfold string_length, row_payload_z_28.
    rewrite Heq.
    unfold c_string.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_concatenate_entail_wit_5_split_goal_spatial : concatenate_entail_wit_5_split_goal_spatial.
Proof.
  pre_process.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr in Hmerge.
  change
    (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil))
      (Znth i rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_concatenate_entail_wit_5 : concatenate_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - apply proof_of_concatenate_entail_wit_5_split_goal_spatial.
  - entailer!.
    + apply proof_of_concatenate_entail_wit_5_split_goal_2.
    + apply proof_of_concatenate_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_concatenate_entail_wit_7_split_goal_1 : concatenate_entail_wit_7_split_goal_1.
Proof.
  pre_process.
  unfold copy_prefix_state_28.
  entailer!.
  destruct PreH13 as [Hz _].
  split; [lia|].
  split; reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_7_split_goal_2 : concatenate_entail_wit_7_split_goal_2.
Proof.
  pre_process.
  unfold total_prefix_state_28 in PreH16.
  destruct PreH16 as [[_ Hi] Htotal].
  replace i with strings_size_pre in * by lia.
  exact Htotal.
Qed.

Lemma proof_of_concatenate_entail_wit_7_split_goal_spatial : concatenate_entail_wit_7_split_goal_spatial.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_concatenate_entail_wit_7 : concatenate_entail_wit_7.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
    cancel (CharArray.undef_full retval total).
  - entailer!.
    + apply proof_of_concatenate_entail_wit_7_split_goal_2.
    + apply proof_of_concatenate_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_concatenate_entail_wit_8_split_goal_1 : concatenate_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8_split_goal_2 : concatenate_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8_split_goal_3 : concatenate_entail_wit_8_split_goal_3.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8_split_goal_4 : concatenate_entail_wit_8_split_goal_4.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8_split_goal_spatial : concatenate_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8 : concatenate_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_10_split_goal_1 : concatenate_entail_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_10_split_goal_2 : concatenate_entail_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_10_split_goal_3 : concatenate_entail_wit_10_split_goal_3.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_10_split_goal_4 : concatenate_entail_wit_10_split_goal_4.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_10_split_goal_spatial : concatenate_entail_wit_10_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_10 : concatenate_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_11 : concatenate_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_13_split_goal_1 : concatenate_entail_wit_13_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_13_split_goal_2 : concatenate_entail_wit_13_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_13_split_goal_spatial : concatenate_entail_wit_13_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_13 : concatenate_entail_wit_13.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_14 : concatenate_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_concatenate_return_wit_1 : concatenate_return_wit_1.
Proof. Admitted. 
