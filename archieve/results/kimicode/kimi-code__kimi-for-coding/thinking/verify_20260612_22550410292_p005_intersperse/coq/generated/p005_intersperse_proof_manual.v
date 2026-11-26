Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260612_22550410292_p005_intersperse Require Import p005_intersperse_goal.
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
  Exists (Znth 0 l 0 :: nil).
  sep_apply (IntArray.seg_single out_pre 0 (Znth 0 l 0)).
  replace 1 with (0 + 1) by lia.
  entailer!.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  pre_process.
  Exists (app (app outl_2 (cons delimeter_pre nil)) (cons (Znth i l 0) nil)).
  entailer!.
  rewrite Zlength_app. rewrite Zlength_app. rewrite Zlength_cons, Zlength_nil. rewrite Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  Exists outl_2.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  assert (Hk : k = (2 * numbers_size_pre) - 1) by lia.
  subst k.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 ((2 * numbers_size_pre) - 1) outl_2).
  replace (out_pre + 0 * sizeof (INT)) with out_pre by lia.
  replace ((2 * numbers_size_pre) - 1 - 0) with ((2 * numbers_size_pre) - 1) by lia.
  entailer!.
Qed.
