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
From SimpleC.EE.CAV.verify_20260625_08144615263_p104_unique_digits Require Import p104_unique_digits_goal.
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
  intros. pre_process. Left. split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. apply odd_scan_init. assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_1 : has_only_odd_digits_int_entail_wit_4_1.
Proof.
  intros. pre_process. Right. split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite H4 in H3. apply odd_scan_even_quot.
      * exact H3.
      * lia.
      * exact H.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. pose proof (Z.quot_pos num 10 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_2 : has_only_odd_digits_int_entail_wit_4_2.
Proof.
  intros. pre_process. Left. split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite H4 in H3. rewrite H4. apply odd_scan_odd_quot.
      * exact H3.
      * lia.
      * exact H.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. pose proof (Z.quot_pos num 10 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Proof.
  intros. pre_process. Right. split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. apply has_even_digit_done with (num := num) (u := u). assumption. assumption.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Proof.
  intros. pre_process. Left. split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. apply only_odd_digits_done with (num := num) (u := u).
      * assumption.
      * right. exact H2.
      * assumption.
      * lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_3 : has_only_odd_digits_int_return_wit_3.
Proof.
  intros. pre_process. Right. split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. apply has_even_digit_done with (num := num) (u := u). assumption. exact H.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  intros. pre_process. Exists nil. split_pure_spatial.
  - rewrite (IntArray.seg_empty retval_2 0 0).
    cancel (IntArray.full x_pre x_size_pre input_l).
    cancel ((&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2)).
    cancel ((&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 0)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 x_size_pre).
    split_pure_spatial.
    + cancel (IntArray.undef_seg retval_2 0 x_size_pre).
    + dump_pre_spatial. reflexivity.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold unique_digits_prefix. split. lia. simpl. reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  intros. pre_process.
  Exists (output_l_2 ++ cons (Znth i input_l 0) nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (app output_l_2 (cons (Znth i input_l 0) nil))).
    cancel (IntArray.undef_seg data (output_size + 1) x_size_pre).
    cancel (IntArray.full x_pre x_size_pre input_l).
    cancel ((&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data)).
    cancel ((&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite (Zlength_app output_l_2 (Znth i input_l 0 :: nil)). rewrite Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. apply unique_digits_prefix_add_step.
      * split. assumption. rewrite <- H11. assumption.
      * assumption.
      * assumption.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  intros. pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.full x_pre x_size_pre input_l).
    cancel ((&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data)).
    cancel ((&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0)).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size x_size_pre).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. apply unique_digits_prefix_skip_step.
      * split. assumption. rewrite <- H11. assumption.
      * assumption.
      * assumption.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  intros. pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 x_size_pre sorted_full_l).
    cancel ((&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2)).
    cancel ((&( out # "<anonymous struct>" ->ₛ "size") # Int |-> output_size_2)).
    cancel (IntArray.full x_pre x_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      apply problem_104_spec_of_sorted with (filtered := output_l_2).
      * assert (Hi : i = Zlength input_l) by lia.
        rewrite <- Hi. assumption.
      * assumption.
      * assumption.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  intros. pre_process.
  split_pures.
  + dump_pre_spatial.
    assert (0 < Znth i input_l 0 < INT_MAX) as Hnth.
    { apply problem_104_pre_Znth.
      - assumption.
      - split. assumption. rewrite <- H9. assumption. }
    destruct Hnth as [_ Hmax]. exact Hmax.
  + dump_pre_spatial.
    assert (0 < Znth i input_l 0 < INT_MAX) as Hnth.
    { apply problem_104_pre_Znth.
      - assumption.
      - split. assumption. rewrite <- H9. assumption. }
    destruct Hnth as [Hpos _]. exact Hpos.
Qed.

