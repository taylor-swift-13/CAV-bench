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
From SimpleC.EE.CAV.verify_20260617_1745046118_p104_unique_digits Require Import p104_unique_digits_goal.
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
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. constructor. lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_1 : has_only_odd_digits_int_entail_wit_4_1.
Proof.
  pre_process.
  subst u.
  assert (Hstep : odd_digit_scan_state value_pre (num ÷ 10) 0).
  { apply odd_scan_even_quot; try assumption; lia. }
  assert (0 <= num ÷ 10 <= value_pre) as [Hlow Hhigh].
  { eapply odd_digit_scan_state_bounds; [lia | exact Hstep]. }
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact Hlow.
    + dump_pre_spatial. exact Hhigh.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hstep.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_2 : has_only_odd_digits_int_entail_wit_4_2.
Proof.
  pre_process.
  subst u.
  assert (Hstep : odd_digit_scan_state value_pre (num ÷ 10) 1).
  { apply odd_scan_odd_quot; try assumption; lia. }
  assert (0 <= num ÷ 10 <= value_pre) as [Hlow Hhigh].
  { eapply odd_digit_scan_state_bounds; [lia | exact Hstep]. }
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact Hlow.
    + dump_pre_spatial. exact Hhigh.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hstep.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      eapply has_even_digit_done; eassumption.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Proof.
  pre_process.
  subst u.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      eapply only_odd_digits_done with (num := num) (u := 1).
      * eassumption.
      * right; reflexivity.
      * lia.
      * discriminate.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_3 : has_only_odd_digits_int_return_wit_3.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      eapply has_even_digit_done; eassumption.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  split_pure_spatial.
  - sep_apply_l_atomic
      (SeparationLogic.naive_C_Rules.IntArray.undef_full_split_to_undef_seg
         retval_2 0 x_size_pre).
    + dump_pre_spatial. lia.
    + cancel (IntArray.undef_seg retval_2 0 x_size_pre).
      cancel (IntArray.full x_pre x_size_pre input_l).
      cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
      cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
      rewrite (SeparationLogic.naive_C_Rules.IntArray.undef_seg_empty retval_2 0).
      rewrite (SeparationLogic.naive_C_Rules.IntArray.seg_empty retval_2 0 0).
      split_pure_spatial.
      * cancel.
      * dump_pre_spatial. lia.
  - split_pures.
    all: dump_pre_spatial; simpl in *;
      try assumption;
      try lia;
      try reflexivity;
      try (unfold unique_digits_prefix; split; [lia | simpl; reflexivity]).
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ (Znth i input_l 0 :: nil)).
  split_pure_spatial.
  - cancel (IntArray.full x_pre x_size_pre input_l).
    cancel (IntArray.undef_seg data (output_size + 1) x_size_pre).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ (Znth i input_l 0 :: nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, H10.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + prop_apply_p (SeparationLogic.naive_C_Rules.IntArray.full_Zlength x_pre x_size_pre input_l).
      Intros_p Hzlen.
      dump_pre_spatial.
      eapply (unique_digits_prefix_add_step input_l i output_l_2).
      * lia.
      * exact H13.
      * exact H0.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data output_size x_size_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel (IntArray.full x_pre x_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. lia.
    + prop_apply_p (SeparationLogic.naive_C_Rules.IntArray.full_Zlength x_pre x_size_pre input_l).
      Intros_p Hzlen.
      dump_pre_spatial.
      eapply (unique_digits_prefix_skip_step input_l i output_l_2).
      * lia.
      * exact H13.
      * exact H0.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel (IntArray.full x_pre x_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel (IntArray.full data_2 x_size_pre sorted_full_l).
  - split_pures.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H5.
    + prop_apply_p (SeparationLogic.naive_C_Rules.IntArray.full_Zlength x_pre x_size_pre input_l).
      Intros_p Hzlen.
      dump_pre_spatial.
      eapply problem_104_spec_of_sorted with (filtered := output_l_2).
      * replace (Zlength input_l) with i by lia.
        exact H20.
      * exact H6.
      * exact H7.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hidx : 0 <= i < Zlength input_l) by lia.
    pose proof (problem_104_pre_Znth input_l i H5 Hidx) as Hrange.
    lia.
  - dump_pre_spatial.
    assert (Hidx : 0 <= i < Zlength input_l) by lia.
    pose proof (problem_104_pre_Znth input_l i H5 Hidx) as Hrange.
    lia.
Qed.
