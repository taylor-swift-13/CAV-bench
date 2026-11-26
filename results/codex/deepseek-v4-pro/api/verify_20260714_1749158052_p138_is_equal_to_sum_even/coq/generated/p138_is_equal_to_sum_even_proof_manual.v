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
From SimpleC.EE.CAV.verify_20260714_1749158052_p138_is_equal_to_sum_even Require Import p138_is_equal_to_sum_even_goal.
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
  - Intros_p Hmod.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hmod.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    unfold problem_138_spec.
    split.
    + intros H. exfalso. apply H. reflexivity.
    + intros [Hge Hmod2]. exfalso.
      pose proof (Z.rem_mod_eq_0 n_pre 2) as Hrem_mod.
      assert (H2_neq_0 : 2 <> 0) by discriminate.
      apply Hrem_mod in H2_neq_0.
      destruct H2_neq_0 as [Hforward Hbackward].
      apply Hmod.
      apply Hbackward.
      exact Hmod2.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_2 : p138_is_equal_to_sum_even_return_wit_2.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt.
    Intros_p Hmod.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hlt.
    Intros_p Hmod.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    unfold problem_138_spec.
    split.
    + intros H. exfalso. apply H. reflexivity.
    + intros [Hge Hmod2]. exfalso. lia.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_3 : p138_is_equal_to_sum_even_return_wit_3.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge.
    Intros_p Hmod.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hge.
    Intros_p Hmod.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    unfold problem_138_spec.
    split.
    + intros H.
      pose proof (Z.rem_mod_eq_0 n_pre 2) as Hrem_mod.
      assert (H2_neq_0 : 2 <> 0) by discriminate.
      apply Hrem_mod in H2_neq_0.
      destruct H2_neq_0 as [Hforward Hbackward].
      apply Hforward in Hmod.
      split; [lia | exact Hmod].
    + intros [Hge' Hmod']. lia.
Qed.
