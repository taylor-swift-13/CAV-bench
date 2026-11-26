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
From SimpleC.EE.CAV.verify_20260618_1057209348_p005_intersperse Require Import p005_intersperse_goal.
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
  Exists (cons (Znth 0 l 0) nil).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_single out_pre 0 (Znth 0 l 0)).
    cancel (IntArray.seg out_pre 0 (0 + 1) (Znth 0 l 0 :: nil)).
    cancel (IntArray.full numbers_pre numbers_size_pre l).
    replace (0 + 1) with 1 by lia.
    cancel (IntArray.undef_seg out_pre 1 (2 * numbers_size_pre - 1)).
  - entailer!.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_3 : p005_intersperse_entail_wit_3.
Proof.
  pre_process.
  Exists (outl_2 ++ delimeter_pre :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.seg out_pre 0 (k + 1) (outl_2 ++ delimeter_pre :: nil)).
    cancel (IntArray.undef_seg out_pre (k + 1) (2 * numbers_size_pre - 1)).
  - entailer!.
    rewrite Zlength_app_cons.
    lia.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_4 : p005_intersperse_entail_wit_4.
Proof.
  pre_process.
  Exists (outl_2 ++ Znth i l 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.seg out_pre 0 (k + 1) (outl_2 ++ Znth i l 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (k + 1) (2 * numbers_size_pre - 1)).
  - entailer!.
    rewrite Zlength_app_cons.
    lia.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  Exists outl_2.
  split_pure_spatial.
  - replace (2 * numbers_size_pre - 1) with k by lia.
    rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.seg_to_full out_pre 0 k outl_2).
    replace (out_pre + 0 * sizeof(INT)) with out_pre by lia.
    replace (k - 0) with k by lia.
    cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.full out_pre k outl_2).
  - entailer!.
Qed.
