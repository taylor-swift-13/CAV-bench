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
From SimpleC.EE.CAV.proof_20260625_14501817063_p138_is_equal_to_sum_even Require Import p138_is_equal_to_sum_even_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p138_is_equal_to_sum_even.
Local Open Scope sac.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_1 : p138_is_equal_to_sum_even_return_wit_1.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hodd.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hodd.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    unfold problem_138_spec.
    split.
    + intro Hfalse.
      exfalso.
      apply Hfalse.
      reflexivity.
    + intros [_ Heven].
      apply Z.mod_divide in Heven; [| lia].
      destruct Heven as [k Hk].
      subst n_pre.
      exfalso.
      apply Hodd.
      apply Z.rem_mul.
      lia.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_2 : p138_is_equal_to_sum_even_return_wit_2.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt8.
    Intros_p Heven.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hlt8.
    Intros_p Heven.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    unfold problem_138_spec.
    split.
    + intro Hfalse.
      exfalso.
      apply Hfalse.
      reflexivity.
    + intros [Hge8 _].
      exfalso.
      lia.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_3 : p138_is_equal_to_sum_even_return_wit_3.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge8.
    Intros_p Heven.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hge8.
    Intros_p Heven.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    unfold problem_138_spec.
    split.
    + intro Hnz.
      split.
      * lia.
      * apply Z.rem_divide in Heven; [| lia].
        destruct Heven as [k Hk].
        subst n_pre.
        apply Z.mod_mul.
        lia.
    + intro Hspec.
      discriminate.
Qed.
