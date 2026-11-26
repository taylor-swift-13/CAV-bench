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
From SimpleC.EE.CAV.verify_20260618_17231224990_p104_unique_digits Require Import p104_unique_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p104_unique_digits.
Local Open Scope sac.

Lemma proof_of_has_only_odd_digits_int_entail_wit_1 : has_only_odd_digits_int_entail_wit_1.
Proof.
  pre_process.
  left.
  eapply split_pure_and_spatial_goals.
  { entailer!. }
  { entailer!.
    apply odd_scan_init; lia. }
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_1 : has_only_odd_digits_int_entail_wit_4_1.
Proof.
  pre_process.
  right.
  eapply split_pure_and_spatial_goals.
  { entailer!. }
  { entailer!.
    apply odd_scan_even_quot; auto. }
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_2 : has_only_odd_digits_int_entail_wit_4_2.
Proof.
  pre_process.
  left.
  eapply split_pure_and_spatial_goals.
  { entailer!. }
  { entailer!.
    rewrite H6.
    apply odd_scan_odd_quot; auto. }
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Proof.
  pre_process.
  right.
  eapply split_pure_and_spatial_goals.
  { entailer!. }
  { entailer!.
    apply has_even_digit_done with (num := num) (u := u); auto. }
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Proof.
  pre_process.
  left.
  eapply split_pure_and_spatial_goals.
  { entailer!. }
  { entailer!.
    apply only_odd_digits_done with (num := num) (u := u); auto; lia. }
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_3 : has_only_odd_digits_int_return_wit_3.
Proof.
  pre_process.
  right.
  eapply split_pure_and_spatial_goals.
  { entailer!. }
  { entailer!.
    apply has_even_digit_done with (num := num) (u := u); auto. }
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 x_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 x_size_pre).
    cancel (IntArray.full x_pre x_size_pre input_l).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial.
      unfold unique_digits_prefix.
      split; simpl; try lia.
      reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ [Znth i input_l 0]).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ [Znth i input_l 0])).
    cancel (IntArray.undef_seg data (output_size + 1) x_size_pre).
    cancel (IntArray.full x_pre x_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      eapply unique_digits_prefix_add_step; eauto; lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size x_size_pre).
    cancel (IntArray.full x_pre x_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      eapply unique_digits_prefix_skip_step; eauto; lia.
    + dump_pre_spatial. exact H4.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = x_size_pre) by lia.
  subst i.
  Exists sorted_full_l, sorted_l, output_size_2, data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 x_size_pre sorted_full_l).
    cancel (IntArray.full x_pre x_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
  - repeat split_pures.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      eapply problem_104_spec_of_sorted; eauto.
      rewrite <- H6.
      exact H8.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    eapply problem_104_pre_Znth; eauto; lia.
  - dump_pre_spatial.
    eapply problem_104_pre_Znth; eauto; lia.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_6_pure : p104_unique_digits_partial_solve_wit_6_pure.
Proof.
  pre_process.
  repeat split_pures; dump_pre_spatial; lia.
Qed.
