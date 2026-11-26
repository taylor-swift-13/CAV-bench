Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260623_1904058780_p005_intersperse Require Import p005_intersperse_goal.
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
  rewrite (IntArray.full_unfold out_pre 1 nil (Znth 0 l 0)).
  rewrite (IntArray.seg_empty out_pre 1 1).
  split_pure_spatial.
  - cancel. entailer!.
  - split_pures; dump_pre_spatial; try lia;
      rewrite Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_3 : p005_intersperse_entail_wit_3.
Proof.
  pre_process.
  Exists (outl_2 ++ delimeter_pre :: nil).
  split_pure_spatial.
  - cancel. entailer!.
  - split_pures; dump_pre_spatial; try lia;
      rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_4 : p005_intersperse_entail_wit_4.
Proof.
  pre_process.
  Exists (outl_2 ++ Znth i l 0 :: nil).
  split_pure_spatial.
  - cancel. entailer!.
  - split_pures; dump_pre_spatial; try lia;
      rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_5 : p005_intersperse_entail_wit_5.
Proof.
  pre_process.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  assert (Hk : k = 2 * numbers_size_pre - 1) by lia.
  subst k.
  Exists outl_2.
  rewrite (IntArray.undef_seg_empty out_pre (2 * numbers_size_pre - 1)).
  split_pure_spatial.
  - cancel. entailer!.
  - split_pures; dump_pre_spatial; lia.
Qed.
