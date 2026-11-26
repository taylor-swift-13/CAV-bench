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
From SimpleC.EE.CAV.verify_20260723_2046395503_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p100_make_a_pile.
Local Open Scope sac.

(** safety_wit_3: n_pre + 2*i within INT range, from pile_int_range *)
Lemma proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold pile_int_range in H1.
    specialize (H1 i).
    assert (0 <= i < n_pre) as Hbound by (split; [exact H4 | exact H]).
    apply H1 in Hbound.
    lia.
  - dump_pre_spatial.
    unfold pile_int_range in H1.
    specialize (H1 i).
    assert (0 <= i < n_pre) as Hbound by (split; [exact H4 | exact H]).
    apply H1 in Hbound.
    lia.
Qed.

(** safety_wit_4: 2*i within INT range *)
Lemma proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold pile_int_range in H1.
    specialize (H1 i).
    assert (0 <= i < n_pre) as Hbound by (split; [exact H4 | exact H]).
    apply H1 in Hbound.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

(** entail_wit_1: match struct field with existential *)
Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process.
  Exists retval_2.
  entailer!.
Qed.

(** entail_wit_2: loop entry - create empty prefix *)
Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  Exists data (sublist 0 0 (make_pile n_pre)) (make_pile n_pre).
  split_pure_spatial; [entailer! | split_pures; dump_pre_spatial; try reflexivity; try lia].
Qed.

(** entail_wit_3: loop body - sublist update after one step *)
Lemma proof_of_p100_make_a_pile_entail_wit_3 : p100_make_a_pile_entail_wit_3.
Proof.
  pre_process.
  Exists out_data_2 (sublist 0 (i + 1) (make_pile n_pre)) (make_pile n_pre).
  split_pure_spatial; [entailer! | split_pures; dump_pre_spatial; try reflexivity; try lia].
Qed.

(** return_wit_1: main proof - from loop invariant to function Ensure *)
Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  pre_process.
  assert (i = n_pre) as Hi_eq by lia.
  subst i.
  Exists (make_pile n_pre) n_pre data_2.
  split_pure_spatial; [entailer! | split_pures; dump_pre_spatial; try reflexivity; try lia].
Qed.