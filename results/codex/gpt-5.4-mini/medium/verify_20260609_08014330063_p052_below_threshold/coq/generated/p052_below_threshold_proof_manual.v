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
From SimpleC.EE.CAV.verify_20260609_08014330063_p052_below_threshold Require Import p052_below_threshold_goal.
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
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros j [Hj0 Hjlt].
      assert (j < i \/ j = i) as Hji by lia.
      destruct Hji as [Hlt | ->].
      * match goal with
        | Hprefix : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j input_l 0) < t_pre)) |- _ =>
            apply Hprefix; lia
        end.
      * exact H.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  right.
  repeat split.
  - congruence.
  - intros _ i0 Hi0.
    rewrite Hlen in Hi0.
    apply H5.
    lia.
  - exact H6.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  left.
  repeat split.
  - intro Hall.
    assert (0 <= i < Zlength input_l) by (rewrite Hlen; lia).
    specialize (Hall i H8).
    lia.
  - intros Hfalse.
    discriminate.
  - exact H7.
Qed.
