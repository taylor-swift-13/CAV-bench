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
From SimpleC.EE.CAV.verify_20260616_1753158760_p161_solve Require Import p161_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p161_solve.
Local Open Scope sac.

Lemma proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full retval (len + 1)).
  - split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + unfold contains_letter_prefix.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Proof.
  pre_process.
  Exists nil.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty out 0).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out 0 nil).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - split_pures; try lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_6 : p161_solve_entail_wit_6.
Proof.
  pre_process.
  Exists nil.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty out 0).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out 0 nil).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - split_pures; try lia.
Qed.
