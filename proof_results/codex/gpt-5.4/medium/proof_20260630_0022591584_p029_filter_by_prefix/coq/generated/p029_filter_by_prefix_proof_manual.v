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
From SimpleC.EE.CAV.proof_20260630_0022591584_p029_filter_by_prefix Require Import p029_filter_by_prefix_goal.
From SimpleC.EE.CAV.proof_20260630_0022591584_p029_filter_by_prefix Require Import p029_filter_by_prefix_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p029_filter_by_prefix.
Local Open Scope sac.

Lemma proof_of_filter_by_prefix_entail_wit_1 : filter_by_prefix_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  unfold filter_prefix_state_29, filter_prefix_prefix_29.
  simpl.
  unfold store_string.
  sep_apply PtrArray.undef_full_to_undef_seg.
  rewrite (PtrArray.seg_empty retval_3 0 0).
  entailer!.
  destruct PreH7 as [Hrows_len _].
  lia.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_2 : filter_by_prefix_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_4 : filter_by_prefix_entail_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_5 : filter_by_prefix_entail_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_6 : filter_by_prefix_entail_wit_6.
Proof.
  pre_process.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_7 : filter_by_prefix_entail_wit_7.
Proof.
  pre_process.
Qed.

Lemma proof_of_filter_by_prefix_return_wit_1 : filter_by_prefix_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_filter_by_prefix_partial_solve_wit_4_pure_split_goal_1 : filter_by_prefix_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_filter_by_prefix_partial_solve_wit_4_pure : filter_by_prefix_partial_solve_wit_4_pure.
Proof.
  pre_process.
Qed.
