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
From SimpleC.EE.CAV.verify_20260621_2349591901_p104_unique_digits Require Import p104_unique_digits_goal.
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
  entailer!.
  constructor; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_1 : has_only_odd_digits_int_entail_wit_4_1.
Proof.
  pre_process.
  Right.
  entailer!.
  subst u.
  apply odd_scan_even_quot; try assumption; try lia.
  all: try (apply Z.quot_pos; lia); try (apply Z.quot_le_upper_bound; lia).
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_2 : has_only_odd_digits_int_entail_wit_4_2.
Proof.
  pre_process.
  Left.
  entailer!.
  subst u.
  apply odd_scan_odd_quot; try assumption; try lia.
  all: try (apply Z.quot_pos; lia); try (apply Z.quot_le_upper_bound; lia).
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  apply has_even_digit_done with (num := num) (u := u); assumption.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  apply only_odd_digits_done with (num := num) (u := u); auto; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_3 : has_only_odd_digits_int_return_wit_3.
Proof.
  pre_process.
  Right.
  entailer!.
  apply has_even_digit_done with (num := num) (u := u); assumption.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  pre_process.
  Exists (nil : list Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 x_size_pre).
  cancel.
  rewrite (IntArray.seg_empty retval_2 0 0).
  cancel.
  entailer!.
  unfold unique_digits_prefix; simpl.
  change (sublist 0 0 input_l) with (@nil Z).
  split; [lia | reflexivity].
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  pre_process.
  Exists (app output_l_2 (cons (Znth i input_l 0) nil)).
  entailer!.
  apply unique_digits_prefix_add_step; try assumption; try lia.
  rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  apply unique_digits_prefix_skip_step; try assumption; try lia.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  entailer!.
  replace i with (Zlength input_l) in * by lia.
  apply (problem_104_spec_of_sorted input_l output_l_2 sorted_l); assumption.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  pre_process.
  entailer!.
  all: pose proof (problem_104_pre_Znth input_l i H12 ltac:(lia)) as Hbound;
       destruct Hbound as [Hlo Hhi];
       assumption.
Qed.

