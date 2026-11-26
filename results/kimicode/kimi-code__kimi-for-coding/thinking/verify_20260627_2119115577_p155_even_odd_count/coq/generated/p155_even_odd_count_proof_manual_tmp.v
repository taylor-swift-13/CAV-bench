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
From SimpleC.EE.CAV.verify_20260627_2119115577_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p155_even_odd_count.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
  all: try entailer!.
  Show.
  all: try (unfold Zabs; rewrite Z.abs_eq; auto).
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
  all: try entailer!.
  Show.
  all: try (unfold Zabs; rewrite Z.abs_neq; auto).
Qed.

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  pre_process.
  Exists (cons n2 (cons n1 nil)) 2 retval_2.
  all: try entailer!.
  Show.
  sep_apply_l_atomic (IntArray.seg_single retval_2 0 n2).
  sep_apply_l_atomic (IntArray.seg_single retval_2 1 n1).
  sep_apply_l_atomic (IntArray.seg_merge_to_full retval_2 0 1 2 (cons n2 nil) (cons n1 nil)).
  2: { lia. }
  all: try entailer!.
  Show.
  replace (retval_2 + 0 * IntArray.sizeA) with retval_2 by lia.
  simpl.
  cancel (IntArray.full retval_2 2 (n2 :: n1 :: nil)).
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p155_even_odd_count_entail_wit_2_1 : p155_even_odd_count_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p155_even_odd_count_entail_wit_2_2 : p155_even_odd_count_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p155_even_odd_count_entail_wit_3 : p155_even_odd_count_entail_wit_3.
Proof.
  pre_process.
  entailer!.
Admitted.
