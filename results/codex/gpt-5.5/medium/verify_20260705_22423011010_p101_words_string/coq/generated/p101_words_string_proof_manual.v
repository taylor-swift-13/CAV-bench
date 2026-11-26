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
From SimpleC.EE.CAV.verify_20260705_22423011010_p101_words_string Require Import p101_words_string_goal.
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
  unfold words_string_entail_wit_1.
  right.
  intros.
  pre_process.
  Exists (@nil (list Z)).
  unfold words_rows_heap_101.
  entailer!.
  - apply split_scan_state_101_initial.
  - rewrite Zlength_nil; lia.
  - subst retval.
    unfold string_length.
    pose proof (Zlength_nonneg str_l).
    lia.
Qed.

Lemma proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Proof.
  unfold words_string_entail_wit_2_1.
  right.
  intros.
  pre_process.
  Exists rows_2.
  entailer!.
  all: try exact PreH26.
  all: try (unfold word_payload_101; replace (start + 0) with start by lia;
            rewrite Zsublist_nil by lia; reflexivity).
  all: try lia.
Qed.

Lemma proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Proof.
  unfold words_string_entail_wit_2_2.
  right.
  intros.
  pre_process.
  Exists rows_2.
  entailer!.
  all: try exact PreH27.
  all: try (unfold word_payload_101; replace (start + 0) with start by lia;
            rewrite Zsublist_nil by lia; reflexivity).
  all: try lia.
Qed.

Lemma proof_of_words_string_entail_wit_3 : words_string_entail_wit_3.
Proof.
  unfold words_string_entail_wit_3.
  right.
  intros.
  pre_process.
  Exists rows_2.
  entailer!.
  all: try exact PreH22.
  all: try
    (assert (start + k < Zlength str_l) by
        (subst n; subst len; unfold string_length in *; lia);
     pose proof (word_payload_101_step_offset_c_string str_l start k ltac:(lia) ltac:(lia) ltac:(lia)) as Hstep;
     rewrite Hstep;
     reflexivity).
  all: try lia.
Qed.

Lemma proof_of_words_string_entail_wit_4 : words_string_entail_wit_4.
Proof.
  unfold words_string_entail_wit_4.
  right.
  intros.
  pre_process.
  replace (k + 1) with (len + 1) by lia.
  replace (start + k) with i by lia.
  rewrite <- word_row_101_unfold.
  Exists rows_2.
  entailer!.
  all: try exact PreH25.
  all: try exact PreH24.
  all: try exact PreH23.
  all: try assumption.
  all: try match goal with
  | H : Zlength ?p = Zlength ?r |- Zlength ?p = Zlength ?r => exact H
  | H : ?sz = Zlength ?r |- ?sz = Zlength ?r => exact H
  end.
  all: try lia.
Qed.

Lemma proof_of_words_string_entail_wit_5 : words_string_entail_wit_5.
Proof.
  unfold words_string_entail_wit_5.
  left.
  intros.
  pre_process.
  rewrite (PtrArray.undef_seg_unfold data out_size (n + 1)) by
      (subst n; unfold string_length in *; lia).
  rewrite word_row_101_unfold.
  rewrite sizeof_ptr.
  Exists ptrs_2 rows_2.
  entailer!.
  all: try (rewrite word_row_101_unfold; reflexivity).
  all: try assumption.
  all: try lia.
Qed.

Lemma proof_of_words_string_entail_wit_6 : words_string_entail_wit_6.
Proof.
  unfold words_string_entail_wit_6.
  left.
  intros.
  pre_process.
  rewrite sizeof_ptr.
  sep_apply_l_atomic (PtrArray.seg_single data out_size w).
  sep_apply (PtrArray.seg_merge_to_seg data 0 out_size (out_size + 1) ptrs_2 (w :: nil)).
  Exists ptrs_2 rows_2.
  entailer!.
  lia.
Qed.

Lemma proof_of_words_string_entail_wit_7 : words_string_entail_wit_7.
Proof.
  unfold words_string_entail_wit_7.
  intros.
  pre_process.
  Exists ptrs_2 rows_2.
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_8 : words_string_entail_wit_8.
Proof.
  unfold words_string_entail_wit_8.
  right.
  intros.
  pre_process.
  rewrite <- word_row_101_unfold.
  replace (len + 1) with (Zlength (word_row_101 str_l start i)).
  2:{
    rewrite word_row_101_unfold.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Zlength_word_payload_101 by (subst n; unfold string_length in *; lia).
    lia.
  }
  sep_apply (words_rows_heap_101_app_single ptrs_2 rows_2 w (word_row_101 str_l start i)).
  Exists ptrs_2 rows_2 start.
  entailer!.
  apply split_scan_state_101_step_delim_nonempty.
  - exact PreH22.
  - lia.
  - apply is_delim_z_101_true_32; subst n; unfold string_length in *; lia.
  - subst n; unfold string_length in *; lia.
Qed.

Lemma proof_of_words_string_safety_wit_26 : words_string_safety_wit_26.
Proof.
  unfold words_string_safety_wit_26.
  right.
  intros.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst out_size; subst n;
    match goal with
    | H : split_scan_state_101 str_l i start rows |- _ =>
        unfold split_scan_state_101 in H;
        destruct H as [Hb [Hrows Hcur]]
    end;
    rewrite Hrows;
    unfold split_completed_rows_101, split_completed_payloads_101;
    rewrite Zlength_map_101;
    destruct (split_state_nat_101 (Z.to_nat i) str_l) as [payloads cur] eqn:Hst;
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound;
    rewrite Z2Nat.id in Hbound by lia;
    cbn in *;
    assert (Zlength payloads + 1 <= i + 1) by lia;
    assert (i + 1 <= string_length str_l) by lia;
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_words_string_safety_wit_43 : words_string_safety_wit_43.
Proof.
  unfold words_string_safety_wit_43.
  right.
  intros.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst out_size; subst n;
    match goal with
    | H : split_scan_state_101 str_l (string_length str_l) start rows |- _ =>
        unfold split_scan_state_101 in H;
        destruct H as [Hb [Hrows Hcur]]
    | H : split_scan_state_101 str_l n start rows |- _ =>
        unfold split_scan_state_101 in H;
        destruct H as [Hb [Hrows Hcur]]
    end;
    rewrite Hrows;
    unfold split_completed_rows_101, split_completed_payloads_101;
    rewrite Zlength_map_101;
    destruct (split_state_nat_101 (Z.to_nat (string_length str_l)) str_l) as [payloads cur] eqn:Hst;
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound;
    rewrite Z2Nat.id in Hbound by (unfold string_length; pose proof (Zlength_nonneg str_l); lia);
    cbn in *;
    lia.
  - dump_pre_spatial.
    lia.
Qed.
