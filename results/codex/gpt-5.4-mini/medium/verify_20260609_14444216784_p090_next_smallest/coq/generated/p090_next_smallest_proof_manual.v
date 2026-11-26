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
From SimpleC.EE.CAV.verify_20260609_14444216784_p090_next_smallest Require Import p090_next_smallest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p090_next_smallest.
Local Open Scope sac.

Lemma proof_of_p090_next_smallest_entail_wit_1 : p090_next_smallest_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_to_seg lst_pre lst_size_pre input_l).
    rewrite (IntArray.undef_seg_empty lst_pre lst_size_pre).
    cancel.
  - entailer!.
Qed.
