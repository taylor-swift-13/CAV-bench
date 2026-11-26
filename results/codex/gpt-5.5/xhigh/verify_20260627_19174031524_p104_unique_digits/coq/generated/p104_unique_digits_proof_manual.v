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
From SimpleC.EE.CAV.verify_20260627_19174031524_p104_unique_digits Require Import p104_unique_digits_goal.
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
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia.
    apply odd_scan_init; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_1 : has_only_odd_digits_int_entail_wit_4_1.
Proof.
  pre_process.
  subst u.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + rewrite Z.quot_div_nonneg by lia.
      apply Z.div_pos; lia.
    + rewrite Z.quot_div_nonneg by lia.
      assert (num / 10 <= num) by (apply Z.div_le_upper_bound; lia).
      lia.
    + lia.
    + eapply odd_scan_even_quot; eauto; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_2 : has_only_odd_digits_int_entail_wit_4_2.
Proof.
  pre_process.
  subst u.
  Left.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + rewrite Z.quot_div_nonneg by lia.
      apply Z.div_pos; lia.
    + rewrite Z.quot_div_nonneg by lia.
      assert (num / 10 <= num) by (apply Z.div_le_upper_bound; lia).
      lia.
    + lia.
    + eapply odd_scan_odd_quot; eauto; lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_5_1 : has_only_odd_digits_int_entail_wit_5_1.
Proof.
  pre_process.
  subst u.
  Left. Left. Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply has_even_digit_done with (num := num) (u := 0).
    + assumption.
    + reflexivity.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_5_2 : has_only_odd_digits_int_entail_wit_5_2.
Proof.
  pre_process.
  subst u.
  Left. Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply only_odd_digits_done with (num := num) (u := 1).
    + assumption.
    + right; reflexivity.
    + lia.
    + lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_5_3 : has_only_odd_digits_int_entail_wit_5_3.
Proof.
  pre_process.
  subst u.
  Left. Left. Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply has_even_digit_done with (num := num) (u := 0).
    + assumption.
    + reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 x_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try reflexivity;
      try (rewrite ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia);
      try (unfold unique_digits_prefix; split;
           [lia | change (sublist 0 0 input_l) with (@nil Z); reflexivity]).
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_2 : p104_unique_digits_entail_wit_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia;
      try match goal with
          | Hpre : problem_104_pre input_l |- _ =>
              pose proof (problem_104_pre_Znth input_l i Hpre ltac:(lia));
              lia
          end.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_6_1 : p104_unique_digits_entail_wit_6_1.
Proof.
  pre_process.
  Left.
  Exists (output_l_2 ++ current :: nil).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try reflexivity;
      try (rewrite ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia);
      try match goal with
          | Hcur : current = Znth i input_l 0,
            Hprefix : unique_digits_prefix input_l i output_l_2,
            Hodd : only_odd_digits current |- unique_digits_prefix _ _ _ =>
              rewrite Hcur;
              apply unique_digits_prefix_add_step;
              [lia | assumption | rewrite <- Hcur; assumption]
          end.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_6_2 : p104_unique_digits_entail_wit_6_2.
Proof.
  pre_process.
  Right.
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia;
      try match goal with
          | Hcur : current = Znth i input_l 0,
            Hprefix : unique_digits_prefix input_l i output_l_2,
            Heven : has_even_digit current |- unique_digits_prefix _ _ _ =>
              apply unique_digits_prefix_skip_step; try assumption; try lia;
              rewrite <- Hcur; exact Heven
          end.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_8 : p104_unique_digits_entail_wit_8.
Proof.
  pre_process.
  assert (Hi_eq : i = x_size_pre) by lia.
  Exists output_l_2 sorted_full_l sorted_l.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + rewrite <- Hi_eq.
      assumption.
    + apply problem_104_spec_of_sorted with (filtered := output_l_2); try assumption.
      match goal with
      | Hlen : x_size_pre = Zlength input_l |- _ => rewrite <- Hlen
      end.
      rewrite <- Hi_eq.
      assumption.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  pre_process.
  Exists data_l_2 output_l_2 output_size_2 data_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.
