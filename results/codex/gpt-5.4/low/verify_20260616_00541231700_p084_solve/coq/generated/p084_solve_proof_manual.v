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
From SimpleC.EE.CAV.verify_20260616_00541231700_p084_solve Require Import p084_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p084_solve.
Local Open Scope sac.

Lemma proof_of_p084_solve_safety_wit_16 : p084_solve_safety_wit_16.
Proof.
  pre_process.
  apply derivable1s_truep_intros.
  - apply derivable1s_coq_prop_r.
    assert (Hrem : 0 <= Z.rem x 10 < 10) by (apply Z.rem_bound_pos; lia).
    lia.
  - apply derivable1s_coq_prop_r.
    assert (Hrem : 0 <= Z.rem x 10 < 10) by (apply Z.rem_bound_pos; lia).
    lia.
Qed.
