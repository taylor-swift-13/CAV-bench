Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_1601395076_p098_count_upper Require Import p098_count_upper_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p098_count_upper.
Local Open Scope sac.

Lemma count_upper_even_upto_bound :
  forall i l, 0 <= i -> 0 <= count_upper_even_upto i l <= i.
Proof.
  intros. unfold count_upper_even_upto.
  remember (Z.to_nat i) as n.
  assert (i = Z.of_nat n) by (subst; lia).
  subst i.
  induction n as [| n' IH].
  - simpl. lia.
  - rewrite Nat2Z.inj_succ. simpl. destruct (andb _ _) eqn:?; lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_11 : p098_count_upper_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_13 : p098_count_upper_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_15 : p098_count_upper_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_17 : p098_count_upper_safety_wit_17.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_19 : p098_count_upper_safety_wit_19.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
  - dump_pre_spatial.
    assert (Hbound : 0 <= count <= i).
    { match goal with H : count = count_upper_even_upto i l |- _ => rewrite H end.
      apply count_upper_even_upto_bound. lia. }
    lia.
Qed.
