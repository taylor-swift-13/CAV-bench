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
From SimpleC.EE.CAV.verify_20260628_06252525979_p007_filter_by_substring Require Import p007_filter_by_substring_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.StdLib.string_lib.
Require Import p007_filter_by_substring.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_filter_by_substring_entail_wit_1 : filter_by_substring_entail_wit_1.
Proof.
  right.
  intros.
  Exists (@nil (list Z)).
  entailer!.
  unfold filter_substring_state_7, filter_substring_prefix_7.
  simpl.
  destruct PreH6 as [Hrows_len _].
  rewrite Hrows_len.
  lia.
Qed.

Lemma proof_of_filter_by_substring_entail_wit_2 : filter_by_substring_entail_wit_2.
Proof.
  right.
  pre_process.
  destruct PreH10 as [_ Hrows_wf].
  pose proof (Hrows_wf i ltac:(lia)) as Hrow.
  destruct Hrow as [Hrow_eq [Hrow_valid Hrow_len]].
  Exists output_rows_2.
  unfold store_string.
  rewrite Hrow_eq.
  entailer!.
Qed.
