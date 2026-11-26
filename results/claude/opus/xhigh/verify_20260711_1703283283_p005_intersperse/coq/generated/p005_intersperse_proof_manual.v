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
From SimpleC.EE.CAV.verify_20260711_1703283283_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p005_intersperse.
Local Open Scope sac.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  pre_process.
  Exists (app nil (cons (Znth 0 l 0) nil)).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.undef_seg out_pre (k + 1) (2 * numbers_size_pre - 1)).
    cancel (IntArray.seg out_pre 0 (k + 1) (app nil (cons (Znth 0 l 0) nil))).
  - split_pures; dump_pre_spatial;
      try lia;
      try (rewrite ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia).
Qed.

Lemma proof_of_p005_intersperse_entail_wit_3 : p005_intersperse_entail_wit_3.
Proof.
  pre_process.
  Exists (app (app outl_2 (cons delimeter_pre nil)) (cons (Znth i l 0) nil)).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.undef_seg out_pre ((k_2 + 1) + 1) (2 * numbers_size_pre - 1)).
    cancel (IntArray.seg out_pre 0 ((k_2 + 1) + 1) (app (app outl_2 (cons delimeter_pre nil)) (cons (Znth i l 0) nil))).
  - split_pures; dump_pre_spatial;
      try lia;
      try (rewrite ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia).
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  Exists outl_2.
  assert (Hk : k_2 = 2 * numbers_size_pre - 1) by lia.
  rewrite Hk.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 (2 * numbers_size_pre - 1) outl_2).
  replace (out_pre + 0 * sizeof ( INT )) with out_pre by lia.
  replace (2 * numbers_size_pre - 1 - 0) with (2 * numbers_size_pre - 1) by lia.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.full out_pre (2 * numbers_size_pre - 1) outl_2).
  - split_pures; dump_pre_spatial; lia.
Qed.

