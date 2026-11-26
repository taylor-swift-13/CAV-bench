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
From SimpleC.EE.CAV.verify_20260620_09365121328_p073_smallest_change Require Import p073_smallest_change_goal.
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
  pre_process; entailer!.
  - assert (2 * i < Zlength lv) by lia.
    specialize (H5 i H6 H9).
    lia.
  - assert (2 * i < Zlength lv) by lia.
    specialize (H5 i H6 H9).
    lia.
Qed. 

Lemma proof_of_p073_smallest_change_entail_wit_1 : p073_smallest_change_entail_wit_1.
Proof.
  pre_process; entailer!.
  rewrite zdiv_equiv by lia.
  apply Z.div_pos; lia.
Qed. 

Lemma proof_of_p073_smallest_change_entail_wit_2_1 : p073_smallest_change_entail_wit_2_1.
Proof.
  pre_process; entailer!.
  - rewrite H8.
    unfold count_half_mismatches_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    replace (Zlength lv - 1 - i) with (arr_size_pre - 1 - i) by lia.
    destruct (Z.eqb (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)) eqn:Heq.
    + apply Z.eqb_eq in Heq; contradiction.
    + lia.
  - rewrite zdiv_equiv by lia.
    apply Z.div_le_lower_bound; lia.
Qed. 

Lemma proof_of_p073_smallest_change_entail_wit_2_2 : p073_smallest_change_entail_wit_2_2.
Proof.
  pre_process; entailer!.
  - rewrite H8.
    unfold count_half_mismatches_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    replace (Zlength lv - 1 - i) with (arr_size_pre - 1 - i) by lia.
    destruct (Z.eqb (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)) eqn:Heq.
    + lia.
    + apply Z.eqb_neq in Heq; contradiction.
  - rewrite zdiv_equiv by lia.
    apply Z.div_le_lower_bound; lia.
Qed. 

Lemma proof_of_p073_smallest_change_return_wit_1 : p073_smallest_change_return_wit_1.
Proof.
  pre_process; entailer!.
  unfold problem_73_spec.
  rewrite H7.
  rewrite zdiv_equiv in H6 by lia.
  rewrite H2 in H6.
  assert (Zlength lv / 2 < i + 1).
  { apply Z.div_lt_upper_bound; lia. }
  replace i with (Zlength lv / 2) by lia.
  reflexivity.
Qed. 
