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
From SimpleC.EE.CAV.verify_20260613_23020032333_p106_f Require Import p106_f_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p106_f.
Require Import p106_f_lib.
Local Open Scope sac.

Lemma proof_of_p106_f_safety_wit_4 : p106_f_safety_wit_4.
Proof.
  pre_process.
  split_pures;
  try solve [
    dump_pre_spatial;
    match goal with H : s = triangular i |- _ =>
      assert (Hstep : s + (i + 1) = triangular (i + 1))
        by (rewrite H; symmetry; apply triangular_S; lia);
      rewrite Hstep
    end;
    match goal with H : f_seq_int_range ?n |- _ =>
      unfold f_seq_int_range in H;
      specialize (H (i + 1) ltac:(lia));
      destruct H as (? & ? & ?); lia
    end
  ].
Qed.

Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof.
  pre_process.
  split_pures;
  try solve [
    dump_pre_spatial;
    match goal with H : p = factorial i |- _ =>
      assert (Hstep : p * (i + 1) = factorial (i + 1))
        by (rewrite H; symmetry; apply factorial_S; lia);
      rewrite Hstep
    end;
    match goal with H : f_seq_int_range ?n |- _ =>
      unfold f_seq_int_range in H;
      specialize (H (i + 1) ltac:(lia));
      destruct H as (? & ? & ?); lia
    end
  ].
Qed.

Lemma proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  entailer!.
  rewrite (IntArray.seg_empty retval_2 0 0).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  all: try solve [ cancel | entailer! ].
  all: try solve [ rewrite <- H1 in *; assumption | lia | reflexivity ].
Qed.

Lemma proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Proof.
  pre_process.
  Exists (sublist 0 (i + 1) (f_seq n_pre)).
  split_pure_spatial;
  try solve [
    match goal with H : prefix_2 = sublist 0 i (f_seq n_pre) |- _ =>
      rewrite H;
      rewrite f_seq_prefix by lia;
      match goal with Hp : p = factorial i |- _ =>
        assert (Hpi : p * (i + 1) = f_elem (i + 1))
          by (rewrite Hp; symmetry; rewrite factorial_S by lia; apply f_elem_even;
              apply Zeven_iff_mod2; lia);
        rewrite Hpi
      end
    end;
    cancel
  ];
  try solve [
    dump_pre_spatial;
    repeat split; auto; try lia; try reflexivity;
    try (rewrite Zlength_sublist by lia; lia)
  ].
Qed.

Lemma proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Proof.
  pre_process.
  Exists (sublist 0 (i + 1) (f_seq n_pre)).
  split_pure_spatial;
  try solve [
    match goal with H : prefix_2 = sublist 0 i (f_seq n_pre) |- _ =>
      rewrite H;
      rewrite f_seq_prefix by lia;
      match goal with Hs : s = triangular i |- _ =>
        assert (Hsi : s + (i + 1) = f_elem (i + 1))
          by (rewrite Hs; symmetry; rewrite triangular_S by lia; apply f_elem_odd;
              rewrite Zeven_iff_mod2; lia);
        rewrite Hsi
      end
    end;
    cancel
  ];
  try solve [
    dump_pre_spatial;
    repeat split; auto; try lia; try reflexivity;
    try (rewrite Zlength_sublist by lia; lia)
  ].
Qed.

Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof.
  pre_process.
  Exists prefix n_pre data_2.
  assert (Hi : i = n_pre) by lia.
  rewrite Hi in *.
  rewrite (IntArray.undef_seg_empty data_2 n_pre).
  sep_apply (IntArray.seg_to_full data_2 0 n_pre prefix).
  replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
  replace (n_pre - 0) with n_pre by lia.
  split_pure_spatial;
  try solve [ cancel ];
  try solve [
    dump_pre_spatial;
    repeat split; auto; try lia;
    [ match goal with H : prefix = sublist 0 n_pre (f_seq n_pre) |- _ =>
        rewrite H; apply f_seq_full_sublist; lia
      end
    | match goal with H : prefix = sublist 0 n_pre (f_seq n_pre) |- _ =>
        rewrite H; rewrite f_seq_full_sublist by lia;
        unfold problem_106_spec; split; auto; lia
      end ]
  ].
Qed.
