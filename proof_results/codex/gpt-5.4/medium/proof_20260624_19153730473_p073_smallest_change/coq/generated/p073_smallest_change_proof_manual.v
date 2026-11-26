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
From SimpleC.EE.CAV.proof_20260624_19153730473_p073_smallest_change Require Import p073_smallest_change_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p073_smallest_change.
Local Open Scope sac.

Lemma proof_of_p073_smallest_change_safety_wit_9 : p073_smallest_change_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (H5 i H6) as Hr.
    rewrite <- H3 in Hr.
    assert (2 * i < arr_size_pre) by lia.
    specialize (Hr H9).
    lia.
  - dump_pre_spatial.
    pose proof (H5 i H6) as Hr.
    rewrite <- H3 in Hr.
    assert (2 * i < arr_size_pre) by lia.
    specialize (Hr H9).
    lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_1 : p073_smallest_change_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_1 : p073_smallest_change_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst out.
      unfold count_half_mismatches_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (Z.eqb (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0)) eqn:Heq.
      * apply Z.eqb_eq in Heq. rewrite <- H3 in Heq. exfalso. apply H. exact Heq.
      * lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_2 : p073_smallest_change_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst out.
      unfold count_half_mismatches_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (Z.eqb (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0)) eqn:Heq.
      * lia.
      * apply Z.eqb_neq in Heq. rewrite <- H3 in Heq. exfalso. apply Heq. exact H.
Qed.

Lemma proof_of_p073_smallest_change_return_wit_1 : p073_smallest_change_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    unfold problem_73_spec.
    subst out.
    assert (Hi : i = arr_size_pre / 2).
    { apply Z.div_unique with (r := arr_size_pre - 2 * i); lia. }
    rewrite Hi, H2.
    reflexivity.
Qed.
