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
From SimpleC.EE.CAV.proof_20260706_02543711749_p101_words_string Require Import p101_words_string_goal.
From SimpleC.EE.CAV.proof_20260706_02543711749_p101_words_string Require Import p101_words_string_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p101_words_string.
Local Open Scope sac.

Lemma proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Proof.
  right; pre_process.
  Exists (@nil (list Z)).
  pose proof (split_scan_state_101_initial str_l).
  entailer!.
  - subst; apply string_length_nonneg.
Qed. 

Lemma proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Proof.
  right; pre_process.
  Exists output_rows_2.
  pose proof (split_scan_state_101_current_nonempty str_l i start output_rows_2 PreH26 ltac:(lia)).
  pose proof (Zlength_word_payload_101 str_l start i ltac:(lia) ltac:(unfold string_length in *; lia)).
  entailer!.
  all: try solve [
    unfold is_delim_z_101; rewrite PreH4; simpl; reflexivity
  | rewrite PreH4; lia
  | replace (start + 0) with start by lia; apply word_payload_101_empty ].
Qed. 

Lemma proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Proof.
  right; pre_process.
  Exists output_rows_2.
  pose proof (split_scan_state_101_current_nonempty str_l i start output_rows_2 PreH27 ltac:(lia)).
  pose proof (Zlength_word_payload_101 str_l start i ltac:(lia) ltac:(unfold string_length in *; lia)).
  entailer!.
  all: try solve [
    unfold is_delim_z_101; rewrite PreH4; simpl; reflexivity
  | rewrite PreH4; lia
  | replace (start + 0) with start by lia; apply word_payload_101_empty ].
Qed. 

Lemma proof_of_words_string_entail_wit_3 : words_string_entail_wit_3.
Proof.
  right; pre_process.
  Exists output_rows_2.
  entailer!.
  symmetry.
  apply word_payload_101_step_offset_c_string; unfold string_length in *; lia.
Qed. 

Lemma proof_of_words_string_entail_wit_4 : words_string_entail_wit_4.
Proof.
  right; pre_process.
  Exists output_rows_2.
  entailer!.
  replace k with len by lia.
  replace (start + len) with i by lia.
  rewrite word_row_101_unfold.
  cancel.
Qed. 

Lemma proof_of_words_string_entail_wit_5 : words_string_entail_wit_5.
Proof.
  right; pre_process.
  Exists (output_rows_2 ++ cons (word_row_101 str_l start i) (@nil (list Z))).
  assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = true).
  {
    rewrite <- (c_string_Znth_inside str_l i 0)
      by (unfold string_length in *; lia).
    rewrite <- PreH16.
    exact PreH17.
  }
  pose proof (split_scan_state_101_step_delim_nonempty
    str_l i start output_rows_2 PreH25 ltac:(lia) Hdelim
    ltac:(unfold string_length in *; lia)).
  assert (Hrow_len : Zlength (word_row_101 str_l start i) = len + 1).
  {
    rewrite word_row_101_unfold, Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Zlength_word_payload_101 by (unfold string_length in *; lia).
    lia.
  }
  entailer!.
  rewrite <- Hrow_len.
  apply words_rows_heap_101_app_single.
  - lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_words_string_entail_wit_6_1 : words_string_entail_wit_6_1.
Proof.
  right; pre_process.
  Exists output_rows_2.
  assert (start = -1) by lia; subst start.
  pose proof (is_delim_z_101_true_44 str_l i ltac:(unfold string_length in *; lia) PreH3) as Hdelim.
  pose proof (split_scan_state_101_step_delim_empty
    str_l i output_rows_2 PreH26 Hdelim
    ltac:(unfold string_length in *; lia)).
  pose proof (c_string_char_bound str_l i PreH21 ltac:(unfold string_length in *; lia)).
  entailer!.
  rewrite PreH3; reflexivity.
Qed. 

Lemma proof_of_words_string_entail_wit_6_2 : words_string_entail_wit_6_2.
Proof.
  right; pre_process.
  Exists output_rows_2.
  assert (start = -1) by lia; subst start.
  pose proof (is_delim_z_101_true_32 str_l i ltac:(unfold string_length in *; lia) PreH3) as Hdelim.
  pose proof (split_scan_state_101_step_delim_empty
    str_l i output_rows_2 PreH25 Hdelim
    ltac:(unfold string_length in *; lia)).
  pose proof (c_string_char_bound str_l i PreH20 ltac:(unfold string_length in *; lia)).
  entailer!.
  rewrite PreH3; reflexivity.
Qed. 

Lemma proof_of_words_string_entail_wit_7_1 : words_string_entail_wit_7_1.
Proof.
  right; pre_process.
  Exists output_rows_2.
  pose proof (is_delim_z_101_false_from_neq str_l i
    ltac:(unfold string_length in *; lia) PreH4 PreH3) as Hdelim.
  pose proof (split_scan_state_101_step_nondelim_continue
    str_l i start output_rows_2 PreH26 ltac:(lia) Hdelim
    ltac:(unfold string_length in *; lia)).
  pose proof (c_string_char_bound str_l i PreH21 ltac:(unfold string_length in *; lia)).
  entailer!.
Qed. 

Lemma proof_of_words_string_entail_wit_7_2 : words_string_entail_wit_7_2.
Proof.
  right; pre_process.
  Exists output_rows_2.
  assert (start = -1) by lia; subst start.
  pose proof (is_delim_z_101_false_from_neq str_l i
    ltac:(unfold string_length in *; lia) PreH4 PreH3) as Hdelim.
  pose proof (split_scan_state_101_step_nondelim_start
    str_l i output_rows_2 PreH26 Hdelim
    ltac:(unfold string_length in *; lia)).
  pose proof (c_string_char_bound str_l i PreH21 ltac:(unfold string_length in *; lia)).
  entailer!.
Qed. 

Lemma proof_of_words_string_entail_wit_9 : words_string_entail_wit_9.
Proof.
  right; pre_process.
  Exists output_rows_2.
  pose proof (split_scan_state_101_current_nonempty str_l n start output_rows_2).
  assert (i = n) by lia; subst i.
  assert (Hcur : split_scan_current_101 str_l n = word_payload_101 str_l start n)
    by (apply H; assumption || lia).
  assert (Hlen : Zlength (word_payload_101 str_l start n) = n - start).
  { rewrite Zlength_word_payload_101 by (unfold string_length in *; lia); lia. }
  entailer!.
  - replace (start + 0) with start by lia.
    apply word_payload_101_empty.
Qed. 

Lemma proof_of_words_string_entail_wit_10 : words_string_entail_wit_10.
Proof.
  right; pre_process.
  Exists output_rows_2.
  entailer!.
  symmetry.
  apply word_payload_101_step_offset_c_string; unfold string_length in *; lia.
Qed. 

Lemma proof_of_words_string_entail_wit_11_1 : words_string_entail_wit_11_1.
Proof.
  right; pre_process.
  assert (i = n) by lia; subst i.
  assert (start = -1) by lia; subst start.
  pose proof (split_scan_state_101_final_empty str_l output_rows_2).
  assert (Hrows : output_rows_2 = words_output_rows_101 str_l)
    by (apply H; rewrite PreH6 in PreH24; exact PreH24).
  subst output_rows_2.
  pose proof (problem_101_spec_z_words_output_rows_101 str_l PreH20).
  entailer!.
Qed. 

Lemma proof_of_words_string_entail_wit_11_2 : words_string_entail_wit_11_2.
Proof.
  right; pre_process.
  assert (k = len) by lia; subst k.
  assert (Hrows : output_rows_2 ++ cons (word_row_101 str_l start n) (@nil (list Z)) =
    words_output_rows_101 str_l).
  {
    assert (Hstate_final : split_scan_state_101 str_l (Zlength str_l) start output_rows_2).
    { unfold string_length in PreH4. rewrite <- PreH4. exact PreH24. }
    pose proof (split_scan_state_101_final_nonempty str_l start output_rows_2
      Hstate_final ltac:(unfold string_length in *; lia)) as Hfinal.
    fold (string_length str_l) in Hfinal.
    rewrite <- PreH4 in Hfinal.
    exact Hfinal.
  }
  pose proof (problem_101_spec_z_words_output_rows_101 str_l PreH20).
  assert (Hrow_len : Zlength (word_row_101 str_l start n) = len + 1).
  {
    rewrite word_row_101_unfold, Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Zlength_word_payload_101 by (unfold string_length in *; lia).
    lia.
  }
  entailer!.
  - rewrite <- Hrows.
    replace (word_payload_101 str_l start (start + len) ++ cons 0 (@nil Z))
      with (word_row_101 str_l start n).
    + rewrite <- Hrow_len.
      sep_apply (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w
        (word_row_101 str_l start n)).
      * entailer!.
      * lia.
    + rewrite word_row_101_unfold.
      replace (start + len) with n by lia.
      reflexivity.
  - rewrite <- Hrows.
    rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed. 

Lemma proof_of_words_string_return_wit_1 : words_string_return_wit_1.
Proof.
  right; pre_process.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  - rewrite <- PreH9.
    rewrite <- PreH2.
    cancel.
  - rewrite PreH17.
    apply Zlength_words_output_rows_101_le.
Qed. 
