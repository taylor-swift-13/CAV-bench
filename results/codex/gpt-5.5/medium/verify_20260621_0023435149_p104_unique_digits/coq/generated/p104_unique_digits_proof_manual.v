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
From SimpleC.EE.CAV.verify_20260621_0023435149_p104_unique_digits Require Import p104_unique_digits_goal.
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
  split_pure_spatial; [cancel emp|].
  split_pures; dump_pre_spatial; try lia; try assumption.
  apply odd_scan_init; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_1 : has_only_odd_digits_int_entail_wit_4_1.
Proof.
  pre_process.
  Left. Left. Right.
  split_pure_spatial; [cancel emp|].
  split_pures; dump_pre_spatial; try lia; try assumption.
  replace u with 1 in H7 by lia.
  assumption.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_2 : has_only_odd_digits_int_entail_wit_4_2.
Proof.
  pre_process.
  Left. Right.
  split_pure_spatial; [cancel emp|].
  split_pures; dump_pre_spatial; try lia; try assumption.
  replace u with 1 in H7 by lia.
  assumption.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_5_2 : has_only_odd_digits_int_entail_wit_5_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial; [cancel emp|].
  split_pures; dump_pre_spatial; try lia.
  - apply Z.quot_pos; lia.
  - assert (0 <= num ÷ 10 <= num).
    { rewrite Z.quot_div_nonneg by lia.
      split.
      - apply Z.div_pos; lia.
      - apply Z.div_le_upper_bound; lia. }
    lia.
  - replace u with 1 by lia.
    apply odd_scan_odd_quot; try assumption; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_5_3 : has_only_odd_digits_int_entail_wit_5_3.
Proof.
  pre_process.
  Right.
  split_pure_spatial; [cancel emp|].
  split_pures; dump_pre_spatial; try lia.
  - apply Z.quot_pos; lia.
  - assert (0 <= num ÷ 10 <= num).
    { rewrite Z.quot_div_nonneg by lia.
      split.
      - apply Z.div_pos; lia.
      - apply Z.div_le_upper_bound; lia. }
    lia.
  - replace u with 0 by lia.
    apply odd_scan_even_quot; try assumption; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_6_1 : has_only_odd_digits_int_entail_wit_6_1.
Proof.
  pre_process.
  Left. Left. Right.
  split_pure_spatial; [cancel emp|].
  split_pures; dump_pre_spatial; try lia; try assumption.
  apply has_even_digit_done with (num := num) (u := u); try assumption; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_6_2 : has_only_odd_digits_int_entail_wit_6_2.
Proof.
  pre_process.
  Left. Right.
  split_pure_spatial; [cancel emp|].
  split_pures; dump_pre_spatial; try lia; try assumption.
  apply only_odd_digits_done with (num := num) (u := u); try assumption; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_6_3 : has_only_odd_digits_int_entail_wit_6_3.
Proof.
  pre_process.
  Left. Left. Right.
  split_pure_spatial; [cancel emp|].
  split_pures; dump_pre_spatial; try lia; try assumption.
  apply has_even_digit_done with (num := num) (u := u); try assumption; lia.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full x_pre x_size_pre input_l).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 x_size_pre).
    rewrite (IntArray.seg_empty retval_2 0 0).
    cancel (IntArray.undef_seg retval_2 0 x_size_pre).
    split_pure_spatial; [cancel emp|].
    dump_pre_spatial; lia.
  - split_pures; dump_pre_spatial.
    all: try lia.
    all: try assumption.
    all: unfold unique_digits_prefix; simpl; repeat split; try lia.
    all: rewrite sublist_nil; reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ (cons (Znth i input_l 0) nil)).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full x_pre x_size_pre input_l).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ (cons (Znth i input_l 0) nil))).
    cancel (IntArray.undef_seg data (output_size + 1) x_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + apply unique_digits_prefix_add_step; try assumption; lia.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full x_pre x_size_pre input_l).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size x_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    apply unique_digits_prefix_skip_step; try assumption; lia.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full data_2 x_size_pre sorted_full_l).
    cancel (IntArray.full x_pre x_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    apply problem_104_spec_of_sorted with (filtered := output_l_2); try assumption.
    unfold unique_digits_prefix in *.
    destruct H18 as [Hbounds Hout].
    split; [lia|].
    replace i with x_size_pre in Hout by lia.
    rewrite <- H16.
    assumption.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; try lia.
  - pose proof (problem_104_pre_Znth input_l i H8).
    lia.
  - pose proof (problem_104_pre_Znth input_l i H8).
    lia.
Qed.
