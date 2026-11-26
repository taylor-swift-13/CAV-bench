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
From SimpleC.SL Require Import Mem SeparationLogic ArrayLibCore.
From SimpleC.EE.CAV.verify_20260608_2303295427_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  intros out_pre numbers_size_pre numbers_pre l.
  Exists (Znth 0 l 0 :: nil).
  entailer!.
  unfold IntArray.seg.
  simpl.
  entailer!.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  intros l out numbers outl_2 delimeter k numbers_size i.
  Exists (outl_2 ++ delimeter :: Znth i l 0 :: nil).
  entailer!.
  unfold IntArray.seg.
  simpl.
  - rewrite <- app_assoc.
    reflexivity.
  - rewrite Zlength_app.
    repeat rewrite Zlength_cons.
    rewrite H3.
    simpl.
    lia.
Qed.

Lemma proof_of_p005_intersperse_safety_wit_8 : p005_intersperse_safety_wit_8.
Proof.
  intros.
  pre_process.
  prop_apply IntArray.seg_length_range.
  prop_apply IntArray.undef_seg_length_range.
  entailer!.
  rewrite sizeof_int in H4.
  replace (Int.max_unsigned + 1) with 4294967296 in H4 by (vm_compute; reflexivity).
  lia.
Qed.

Lemma proof_of_p005_intersperse_safety_wit_10 : p005_intersperse_safety_wit_10.
Proof.
  intros.
  pre_process.
  prop_apply IntArray.seg_length_range.
  prop_apply IntArray.undef_seg_length_range.
  entailer!.
  rewrite sizeof_int in H4.
  rewrite sizeof_int in H5.
  replace (Int.max_unsigned + 1) with 4294967296 in H4 by (vm_compute; reflexivity).
  replace (Int.max_unsigned + 1) with 4294967296 in H5 by (vm_compute; reflexivity).
  lia.
Qed.
