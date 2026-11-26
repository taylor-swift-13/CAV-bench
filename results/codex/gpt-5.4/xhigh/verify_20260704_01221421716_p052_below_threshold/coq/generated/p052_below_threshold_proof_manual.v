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
From SimpleC.EE.CAV.verify_20260704_01221421716_p052_below_threshold Require Import p052_below_threshold_goal.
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
  - split_pures.
    all: dump_pre_spatial; auto; try lia.
    intros k [Hk0 Hklt].
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + match goal with
      | Hprefix : forall k : Z, (((0 <= k) /\ (k < i)) -> ((Znth k input_l 0) < t_pre)) |- _ =>
          apply Hprefix
      end.
      lia.
    + assert (k = i) by lia.
      subst k.
      match goal with
      | Hcur : (Znth i input_l 0) < t_pre |- _ => exact Hcur
      end.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_52_spec.
      split; [intro Htrue; reflexivity |].
      intro Htrue.
      intros k Hk.
      rewrite Hlen in Hk.
      match goal with
      | Hprefix : forall k : Z, (((0 <= k) /\ (k < i)) -> ((Znth k input_l 0) < t_pre)) |- _ =>
          apply Hprefix
      end.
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
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_52_spec.
      split; [| intro Heq; discriminate Heq].
      intro Hall.
      exfalso.
      pose proof (Hall i ltac:(rewrite Hlen; lia)) as Hi.
      match goal with
      | Hcur : (Znth i input_l 0) >= t_pre |- _ => lia
      end.
Qed.
