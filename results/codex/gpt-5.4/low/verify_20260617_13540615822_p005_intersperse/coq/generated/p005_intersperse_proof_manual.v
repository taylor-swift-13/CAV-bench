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
From SimpleC.EE.CAV.verify_20260617_13540615822_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  pre_process.
  Exists ((Znth 0 l 0) :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    sep_apply_l_atomic (IntArray.seg_single out_pre 0 (Znth 0 l 0)).
    sep_apply_l_atomic (IntArray.seg_to_full out_pre 0 1 (Znth 0 l 0 :: nil)).
    replace (out_pre + 0 * sizeof (INT)) with out_pre by lia.
    replace (1 - 0) with 1 by lia.
    cancel (IntArray.full out_pre 1 (Znth 0 l 0 :: nil)).
    replace (0 + 1) with 1 by lia.
    cancel (IntArray.undef_seg out_pre 1 (2 * numbers_size_pre - 1)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; simpl; reflexivity.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  pre_process.
  Exists (app outl_2 (delimeter_pre :: nil)).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.full out_pre (k + 1) (app outl_2 (delimeter_pre :: nil))).
    cancel (IntArray.undef_seg out_pre (k + 1) (2 * numbers_size_pre - 1)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + entailer!.
      rewrite Zlength_app.
      rewrite Zlength_cons, Zlength_nil.
      rewrite H6.
      lia.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_3 : p005_intersperse_entail_wit_3.
Proof.
  pre_process.
  Exists (app outl_2 ((Znth i l 0) :: nil)).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.full out_pre (k + 1) (app outl_2 (Znth i l 0 :: nil))).
    cancel (IntArray.undef_seg out_pre (k + 1) (2 * numbers_size_pre - 1)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + entailer!.
      rewrite Zlength_app.
      rewrite Zlength_cons, Zlength_nil.
      rewrite H5.
      lia.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  assert (Hk : k = 2 * numbers_size_pre - 1) by lia.
  subst k.
  Exists outl_2.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.full out_pre (2 * numbers_size_pre - 1) outl_2).
    rewrite (IntArray.undef_seg_empty out_pre (2 * numbers_size_pre - 1)).
    cancel emp.
  - dump_pre_spatial. exact H6.
Qed.
