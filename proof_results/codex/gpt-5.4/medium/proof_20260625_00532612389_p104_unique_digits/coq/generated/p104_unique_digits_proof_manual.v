Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.proof_20260625_00532612389_p104_unique_digits Require Import p104_unique_digits_goal.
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
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. apply odd_scan_init. lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_1 : has_only_odd_digits_int_entail_wit_4_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - pose proof (odd_digit_scan_state_bounds value_pre num u ltac:(lia) H7) as [[Hnum_lo Hnum_hi] _].
    split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      replace (num ÷ 10) with (num / 10) by (symmetry; apply Z.quot_div_nonneg; lia).
      apply Z.div_pos; lia.
    + dump_pre_spatial.
      replace (num ÷ 10) with (num / 10) by (symmetry; apply Z.quot_div_nonneg; lia).
      assert (Hdiv : num / 10 <= num).
      { apply Z.div_le_upper_bound; lia. }
      lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite H6 in H7.
      apply odd_scan_even_quot.
      * exact H7.
      * lia.
      * exact H.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_2 : has_only_odd_digits_int_entail_wit_4_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - pose proof (odd_digit_scan_state_bounds value_pre num u ltac:(lia) H7) as [[Hnum_lo Hnum_hi] _].
    split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      replace (num ÷ 10) with (num / 10) by (symmetry; apply Z.quot_div_nonneg; lia).
      apply Z.div_pos; lia.
    + dump_pre_spatial.
      replace (num ÷ 10) with (num / 10) by (symmetry; apply Z.quot_div_nonneg; lia).
      assert (Hdiv : num / 10 <= num).
      { apply Z.div_le_upper_bound; lia. }
      lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      rewrite H6.
      rewrite H6 in H7.
      apply odd_scan_odd_quot.
      * exact H7.
      * lia.
      * exact H.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      eapply has_even_digit_done with (u := u) (num := num); eauto.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - pose proof (odd_digit_scan_state_bounds value_pre num u ltac:(lia) H5) as [_ Hu01].
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      eapply only_odd_digits_done with (u := u) (num := num).
      * exact H5.
      * exact Hu01.
      * lia.
      * lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_3 : has_only_odd_digits_int_return_wit_3.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      eapply has_even_digit_done with (u := u) (num := num); eauto.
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
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - entailer!.
    unfold unique_digits_prefix.
    change (sublist 0 0 input_l) with (@nil Z).
    split.
    + split.
      * apply Z.le_refl.
      * apply Zlength_nonneg.
    + reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  pre_process.
  Exists (app output_l_2 (cons (Znth i input_l 0) nil)).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.full x_pre x_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - entailer!.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    eapply unique_digits_prefix_add_step; eauto.
    rewrite <- H6.
    lia.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      eapply unique_digits_prefix_skip_step; eauto.
      rewrite <- H4.
      lia.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_5 : p104_unique_digits_entail_wit_5.
Proof.
  pre_process.
  assert (Hi : i = x_size_pre) by lia.
  subst i.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_6 : p104_unique_digits_entail_wit_6.
Proof.
  pre_process.
  Exists sorted_full_l.
  Exists sorted_l_2.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      eapply problem_104_spec_of_sorted; eauto.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  pre_process.
  Exists data_l_2.
  Exists sorted_l.
  Exists output_size_2.
  Exists data_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H14.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  pre_process.
  pose proof (problem_104_pre_Znth input_l i H5) as Hcur.
  { rewrite <- H3. lia. }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.
