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
From SimpleC.EE.CAV.verify_20260613_06493114474_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p100_make_a_pile.
Local Open Scope sac.

Local Lemma Zlength_map {A B : Type} (f : A -> B) (l : list A) :
  Zlength (map f l) = Zlength l.
Proof.
  intros. rewrite !Zlength_correct. rewrite length_map. reflexivity.
Qed.

Local Lemma nth_map_default {A B : Type} (f : A -> B) (n : nat) (l : list A) (x : B) (d : A) :
  (n < length l)%nat -> nth n (map f l) x = f (nth n l d).
Proof.
  revert n. induction l as [ | a l' IHl' ].
  - intros n H. inversion H.
  - intros [ | n' ] H.
    + reflexivity.
    + simpl. apply (IHl' n'). simpl in H. lia.
Qed.

Local Lemma Znth_map' {A B : Type} (f : A -> B) (l : list A) (i : Z) (x : B) (d : A) :
  0 <= i < Zlength l -> Znth i (map f l) x = f (Znth i l d).
Proof.
  intros. unfold Znth. apply nth_map_default.
  assert (Z.to_nat i < length l)%nat by (rewrite Zlength_correct in H; lia).
  assert (length (map f l) = length l) by (apply length_map).
  assert (Z.to_nat i < length (map f l))%nat by lia.
  lia.
Qed.

Ltac solve_problem_100_spec n0 :=
  unfold problem_100_spec, problem_100_pre;
  split; [lia | split];
  [ unfold make_pile; rewrite Zlength_map; rewrite Zlength_correct; rewrite Zseq_length; rewrite Z2Nat.id by lia; reflexivity
  | intros idx Hidx;
    assert (Hidx' : (Z.to_nat idx < length (Zseq 0 (Z.to_nat n0)))%nat)
      by (rewrite Zseq_length; rewrite <- Z2Nat.inj_lt by lia; lia);
    assert (Hn : (Z.to_nat idx < Z.to_nat n0)%nat) by (simpl in Hidx'; lia);
    unfold make_pile, Znth;
    rewrite (nth_map_default (fun j => n0 + 2 * j) (Z.to_nat idx) (Zseq 0 (Z.to_nat n0)) 0 0) by exact Hidx';
    rewrite Zseq_nth by exact Hn;
    lia ].

Ltac finish_return n0 :=
  split_pures; dump_pre_spatial;
  try reflexivity; try lia; try tauto;
  repeat match goal with
  | |- n0 = Zlength (make_pile n0) =>
      unfold make_pile; rewrite Zlength_map; rewrite Zlength_correct; rewrite Zseq_length; rewrite Z2Nat.id by lia; reflexivity
  | |- problem_100_spec n0 (make_pile n0) =>
      solve_problem_100_spec n0
  | |- _ = _ =>
      reflexivity
  end.

Ltac specialize_pile_range i :=
  match goal with H : pile_int_range _ |- _ => specialize (H i) end.

Lemma proof_of_p100_make_a_pile_safety_wit_2 : p100_make_a_pile_safety_wit_2.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. specialize_pile_range i. lia.
  - dump_pre_spatial. specialize_pile_range i. lia.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. specialize_pile_range i. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  Exists (@nil Z).
  change (sublist 0 0 (make_pile n0)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  split_pure_spatial;
  [ cancel
  | split_pures; dump_pre_spatial; try reflexivity; try lia; try tauto ].
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  Exists (sublist 0 (i + 1) (make_pile n0)).
  replace (app prefix_2 (cons (n0 + 2 * i) nil))
    with (sublist 0 (i + 1) (make_pile n0)).
  2: {
    subst prefix_2.
    assert (Hlen : Zlength (make_pile n0) = n0) by (
      unfold make_pile; rewrite Zlength_map; rewrite Zlength_correct; rewrite Zseq_length; rewrite Z2Nat.id; lia
    ).
    rewrite (sublist_split 0 (i + 1) i (make_pile n0)) by lia.
    rewrite (sublist_single 0 i (make_pile n0)) by lia.
    f_equal. f_equal.
    unfold make_pile, Znth.
    assert (Hseq : (Z.to_nat i < length (Zseq 0 (Z.to_nat n0)))%nat) by (rewrite Zseq_length; rewrite <- Z2Nat.inj_lt by lia; lia).
    assert (Hn : (Z.to_nat i < Z.to_nat n0)%nat) by (simpl in Hseq; lia).
    rewrite (nth_map_default (fun j => n0 + 2 * j) (Z.to_nat i) (Zseq 0 (Z.to_nat n0)) 0 0) by exact Hseq.
    rewrite Zseq_nth by exact Hn.
    lia.
  }
  split_pure_spatial;
  [ entailer!;
    try (unfold make_pile; rewrite Zlength_map; rewrite Zlength_correct; rewrite Zseq_length; rewrite Z2Nat.id by lia; reflexivity);
    try lia; try tauto
  | split_pures; dump_pre_spatial;
    try reflexivity; try lia; try tauto;
    try solve_problem_100_spec n0;
    try (unfold make_pile; rewrite Zlength_map; rewrite Zlength_correct; rewrite Zseq_length; rewrite Z2Nat.id by lia; reflexivity) ].
Qed.

Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n0) by lia.
  subst i.
  Exists (make_pile n0) n0 data_2.
  replace prefix with (make_pile n0) by (
    rewrite H7;
    symmetry;
    apply sublist_self;
    unfold make_pile;
    rewrite Zlength_map;
    rewrite Zlength_correct;
    rewrite Zseq_length;
    rewrite Z2Nat.id by lia;
    reflexivity
  ).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n0 (make_pile n0)).
  replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
  replace (n0 - 0) with n0 by lia.
  split_pure_spatial;
  [ entailer!
  | finish_return n0 ].
Qed.
