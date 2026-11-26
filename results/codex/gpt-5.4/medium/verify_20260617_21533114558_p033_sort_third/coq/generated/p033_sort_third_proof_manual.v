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
From SimpleC.EE.CAV.verify_20260617_21533114558_p033_sort_third Require Import p033_sort_third_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p033_sort_third.
Local Open Scope sac.

Lemma proof_of_p033_sort_third_entail_wit_1 : p033_sort_third_entail_wit_1.
Proof.
  pre_process.
  destruct (Z.eq_dec l_size_pre 0) as [Hzero | Hnz].
  - Right.
    Exists input_l_2.
    Exists retval_2.
    subst l_size_pre.
    cbv [third_count third_values_prefix].
    simpl.
    repeat (split_pure_spatial || split_pures).
    try cancel (&((retval) # "<anonymous struct>" ->ₛ "data") # Ptr  |-> retval_2).
    try cancel (&((retval) # "<anonymous struct>" ->ₛ "size") # Int  |-> Zlength input_l_2).
    try cancel (IntArray.full l_pre (Zlength input_l_2) input_l_2).
    try cancel (IntArray.undef_full retval_2 (Zlength input_l_2)).
    try rewrite Hzero.
    try rewrite IntArray.undef_full_empty.
    try rewrite IntArray.seg_empty.
    try rewrite IntArray.undef_seg_empty.
    try entailer!.
    repeat first
      [ entailer!
      | reflexivity
      | lia
      | rewrite Hzero; vm_compute; lia ].
  - Left.
    Exists input_l_2.
    Exists retval_2.
    cbv [third_count third_values_prefix].
    simpl.
    repeat (split_pure_spatial || split_pures).
    try cancel (&((retval) # "<anonymous struct>" ->ₛ "data") # Ptr  |-> retval_2).
    try cancel (&((retval) # "<anonymous struct>" ->ₛ "size") # Int  |-> l_size_pre).
    try cancel (IntArray.full l_pre l_size_pre input_l_2).
    try cancel (IntArray.undef_full retval_2 l_size_pre).
    try rewrite IntArray.seg_empty.
    try sep_apply IntArray.undef_full_to_undef_seg.
    try entailer!.
    repeat first
      [ entailer!
      | reflexivity
      | lia
      | vm_compute; lia ].
Qed.

Lemma proof_of_p033_sort_third_entail_wit_2_1 : p033_sort_third_entail_wit_2_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_2_2 : p033_sort_third_entail_wit_2_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_5 : p033_sort_third_entail_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_6 : p033_sort_third_entail_wit_6.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_7 : p033_sort_third_entail_wit_7.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_9 : p033_sort_third_entail_wit_9.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_11 : p033_sort_third_entail_wit_11.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_12_1 : p033_sort_third_entail_wit_12_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_12_2 : p033_sort_third_entail_wit_12_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_return_wit_1 : p033_sort_third_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p033_sort_third_partial_solve_wit_6_pure : p033_sort_third_partial_solve_wit_6_pure.
Proof.
  pre_process.
Qed.
