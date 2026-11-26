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
From SimpleC.EE.CAV.verify_20260609_225746v_p097_multiply Require Import p097_multiply_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p097_multiply.
Local Open Scope sac.

Lemma proof_of_p097_multiply_safety_wit_1 : p097_multiply_safety_wit_1.
Proof.
  unfold p097_multiply_safety_wit_1.
  intros.
  pre_process.
  entailer!.
  unfold he_abs_spec in *.
  - assert (Ha : 0 <= Z.rem retval 10).
    { rewrite H0. apply Z.rem_nonneg. nia. apply Z.abs_nonneg. }
    assert (Hb : 0 <= Z.rem retval_2 10).
    { rewrite H. apply Z.rem_nonneg. nia. apply Z.abs_nonneg. }
    nia.
  - assert (Ha : 0 <= Z.rem retval 10 < 10).
    { rewrite H0. apply Z.rem_bound_pos. apply Z.abs_nonneg. nia. }
    assert (Hb : 0 <= Z.rem retval_2 10 < 10).
    { rewrite H. apply Z.rem_bound_pos. apply Z.abs_nonneg. nia. }
    nia.
Qed.

Lemma proof_of_p097_multiply_return_wit_1 : p097_multiply_return_wit_1.
Proof.
  unfold p097_multiply_return_wit_1.
  intros.
  pre_process.
  entailer!.
  unfold he_abs_spec, problem_97_spec in *.
  subst retval retval_2.
  rewrite Z.rem_mod_nonneg by (apply Z.abs_nonneg || nia).
  rewrite Z.rem_mod_nonneg by (apply Z.abs_nonneg || nia).
  reflexivity.
Qed.
