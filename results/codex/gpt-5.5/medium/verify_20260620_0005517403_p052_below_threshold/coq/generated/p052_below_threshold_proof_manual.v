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
From SimpleC.EE.CAV.verify_20260620_0005517403_p052_below_threshold Require Import p052_below_threshold_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p052_below_threshold.
Local Open Scope sac.

Lemma proof_of_p052_below_threshold_entail_wit_2 : p052_below_threshold_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + match goal with
      | Hprev : forall k : Z, 0 <= k /\ k < i -> Znth k input_l 0 < t_pre |- _ =>
          apply Hprev; lia
      end.
    + assert (k = i) by lia.
      subst k.
      assumption.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia.
    unfold problem_52_spec.
    split; intros _.
    + reflexivity.
    + intros k Hk.
      match goal with
      | Hprev : forall k : Z, 0 <= k /\ k < i -> Znth k input_l 0 < t_pre |- _ =>
          apply Hprev
      end.
      rewrite Hlen in Hk.
      lia.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia.
    unfold problem_52_spec.
    split; intros Hall_or_false.
    + exfalso.
      match goal with
      | Hge : Znth i input_l 0 >= t_pre |- _ =>
          specialize (Hall_or_false i)
      end.
      assert (0 <= i < Zlength input_l).
      {
        rewrite Hlen.
        lia.
      }
      match goal with
      | Hforall : 0 <= i < Zlength input_l -> Znth i input_l 0 < t_pre,
        Hi : 0 <= i < Zlength input_l,
        Hge : Znth i input_l 0 >= t_pre |- _ =>
          specialize (Hforall Hi); lia
      end.
    + discriminate.
Qed.
