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
From SimpleC.EE.CAV.verify_20260616_22153426928_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Local Open Scope sac.

Lemma proof_of_p123_get_odd_collatz_safety_wit_14 : p123_get_odd_collatz_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hpref: odd_collatz_prefix ?n0 ?n ?l,
      Hodd: (n mod 2 = 1),
      Hneq: (n <> 1) |- _ =>
        pose proof (odd_collatz_prefix_odd_step_upper_bound n0 n l Hpref Hodd Hneq) as Hub
    end.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_safety_wit_15 : p123_get_odd_collatz_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hpref: odd_collatz_prefix ?n0 ?n ?l,
      Hodd: (n mod 2 = 1),
      Hneq: (n <> 1) |- _ =>
        pose proof (odd_collatz_prefix_odd_step_upper_bound n0 n l Hpref Hodd Hneq) as Hub
    end.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof.
  pre_process.
  Right.
  Exists (1 :: nil).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_single retval_2 0 1).
    cancel (IntArray.seg retval_2 0 1 (1 :: nil)).
    cancel (IntArray.undef_seg retval_2 1 1024).
    cancel.
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hpre: problem_123_pre ?n |- _ =>
          pose proof (problem_123_pre_pos n Hpre)
      end.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      match goal with
      | Hpre: problem_123_pre ?n |- _ =>
          exact (odd_collatz_prefix_init n Hpre)
      end.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_1 : p123_get_odd_collatz_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      match goal with
      | Hpref: odd_collatz_prefix ?n0 ?n ?l,
        Heven: (n mod 2 <> 1),
        Hneq: (n <> 1) |- _ =>
          exact (odd_collatz_prefix_even_step n0 n l Hpref Heven Hneq)
      end.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_2 : p123_get_odd_collatz_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  Exists (output_l_2 ++ n :: nil).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hpref: odd_collatz_prefix ?n0 ?n ?l,
        Hodd: (n mod 2 = 1),
        Hneq: (n <> 1) |- _ =>
          pose proof (odd_collatz_prefix_odd_step_upper_bound n0 n l Hpref Hodd Hneq) as Hub
      end.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hpref: odd_collatz_prefix ?n0 ?n ?l,
        Hodd: (n mod 2 = 1),
        Hneq: (n <> 1) |- _ =>
          exact (odd_collatz_prefix_odd_step n0 n l Hpref Hodd Hneq)
      end.
Qed.

Lemma proof_of_p123_get_odd_collatz_return_wit_1 : p123_get_odd_collatz_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l, sorted_l, output_size_2, data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 1024 sorted_full_l).
    cancel.
  - split_pures.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      match goal with
      | Hpref: odd_collatz_prefix ?n0 1 ?l0,
        Hsorted: sorted_int_list_by 1 ?l1,
        Hperm: Permutation l0 l1 |- _ =>
          exact (odd_collatz_prefix_problem_123_spec n0 l0 l1 Hpref Hsorted Hperm)
      end.
Qed.

Lemma proof_of_p123_get_odd_collatz_return_wit_2 : p123_get_odd_collatz_return_wit_2.
Proof.
  pre_process.
  Exists sorted_full_l, sorted_l, output_size_2, data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 1024 sorted_full_l).
    cancel.
  - split_pures.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      match goal with
      | Hpref: odd_collatz_prefix ?n0 1 ?l0,
        Hsorted: sorted_int_list_by 1 ?l1,
        Hperm: Permutation l0 l1 |- _ =>
          exact (odd_collatz_prefix_problem_123_spec n0 l0 l1 Hpref Hsorted Hperm)
      end.
Qed.
