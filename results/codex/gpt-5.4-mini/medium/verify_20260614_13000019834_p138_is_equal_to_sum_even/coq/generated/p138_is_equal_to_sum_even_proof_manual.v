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
From SimpleC.EE.CAV.verify_20260614_13000019834_p138_is_equal_to_sum_even Require Import p138_is_equal_to_sum_even_goal.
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
    unfold problem_138_spec, iff.
    split.
    + intros Hfalse. exfalso. apply Hfalse. reflexivity.
    + intros Hcond. destruct Hcond as [_ Hmod].
      exfalso.
      apply Hodd.
      pose proof (Z.mod_divide n_pre 2) as Hmod_div.
      pose proof (Z.rem_divide n_pre 2) as Hrem_div.
      specialize (Hmod_div ltac:(lia)).
      specialize (Hrem_div ltac:(lia)).
      apply (proj2 Hrem_div).
      apply (proj1 Hmod_div).
      exact Hmod.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_2 : p138_is_equal_to_sum_even_return_wit_2.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt.
    Intros_p Heven.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hlt.
    Intros_p Heven.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    unfold problem_138_spec, iff.
    split.
    + intros Hfalse. exfalso. apply Hfalse. reflexivity.
    + intros Hcond. destruct Hcond as [Hge Hmod]. lia.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_3 : p138_is_equal_to_sum_even_return_wit_3.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge.
    Intros_p Heven.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hge.
    Intros_p Heven.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    unfold problem_138_spec, iff.
    pose proof (Z.rem_divide n_pre 2) as Hrem_div.
    pose proof (Z.mod_divide n_pre 2) as Hmod_div.
    specialize (Hrem_div ltac:(lia)).
    specialize (Hmod_div ltac:(lia)).
    split.
    + intros _. split.
      * lia.
      * apply (proj2 Hmod_div).
        apply (proj1 Hrem_div).
        exact Heven.
    + intros _. discriminate.
Qed.
