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
From SimpleC.EE.CAV.verify_20260620_1619336176_p034_unique Require Import p034_unique_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre l1 l2).
    + dump_pre_spatial; lia.
    + rewrite H0. cancel.
  - split_pures; dump_pre_spatial; auto.
    assert (Hl2 : l2 = nil).
    { assert (Hlen : Zlength l2 = 0).
      { rewrite H0, Zlength_app in H4.
        rewrite <- H1 in H4.
        Show. }
Admitted.
