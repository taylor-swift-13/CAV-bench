Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260711_20551927109_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p005_intersperse.
Local Open Scope sac.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  pre_process.
  assert (Heq : intersperse_list (sublist 0 1 l) delimeter_pre = (Znth 0 l 0) :: nil).
  { rewrite sublist_0_1_cons.
    reflexivity. }
  rewrite Heq.
  Exists ((Znth 0 l 0) :: nil).
  split_pure_spatial.
  sep_apply_l_atomic (IntArray.seg_single out_pre 0 (Znth 0 l 0)).
  replace (0 + 1) with 1 by lia.
  cancel. cancel. cancel.
  split_pures.
  dump_pre_spatial. lia.
  dump_pre_spatial. lia.
  dump_pre_spatial. lia.
  dump_pre_spatial. exact H2.
  dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  pre_process.
  Exists (outl_prefix_2 ++ (delimeter :: nil) ++ ((Znth i l 0) :: nil)).
  split_pure_spatial.
  cancel. cancel. cancel.
  split_pures.
  dump_pre_spatial. lia.
  dump_pre_spatial. lia.
  dump_pre_spatial. subst k. lia.
  dump_pre_spatial. exact H4.
  dump_pre_spatial.
  rewrite H4.
Admitted.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  assert (i = numbers_size) by lia.
  subst i.
  subst k.
  Exists outl_prefix.
  split_pure_spatial.
  replace (2 * numbers_size - 1 - (2 * numbers_size - 1)) with 0 by lia.
  rewrite IntArray.undef_seg_empty.
  cancel.
  sep_apply_l_atomic (IntArray.seg_to_full out_pre 0 (2 * numbers_size - 1) outl_prefix).
  replace (out_pre + 0 * sizeof(INT)) with out_pre by ring.
  cancel.
  split_pures.
  dump_pre_spatial.
  rewrite H4.
  rewrite sublist_same by lia.
  reflexivity.
Qed.
