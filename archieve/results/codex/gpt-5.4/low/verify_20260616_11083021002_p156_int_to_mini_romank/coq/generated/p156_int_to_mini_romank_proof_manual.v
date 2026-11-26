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
From SimpleC.EE.CAV.verify_20260616_11083021002_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof.
  pre_process.
  assert (digit_pre = 9) by lia.
  subst digit_pre.
  Exists (cons one_pre (cons ten_pre nil)).
  unfold roman_digit.
  replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
  rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof.
  pre_process.
  assert (digit_pre = 8) by lia.
  subst digit_pre.
  Exists (cons five_pre (cons one_pre (cons one_pre (cons one_pre nil)))).
  unfold roman_digit.
  replace ((((pos_pre + 1) + 1) + 1) + 1) with (pos_pre + 4) by lia.
  replace ((pos_pre + 3) + 1) with (pos_pre + 4) by lia.
  repeat rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof.
  pre_process.
  assert (digit_pre = 7) by lia.
  subst digit_pre.
  Exists (cons five_pre (cons one_pre (cons one_pre nil))).
  unfold roman_digit.
  replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
  replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
  repeat rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof.
  pre_process.
  assert (digit_pre = 6) by lia.
  subst digit_pre.
  Exists (cons five_pre (cons one_pre nil)).
  unfold roman_digit.
  replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
  rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  pre_process.
  assert (digit_pre = 5) by lia.
  subst digit_pre.
  Exists (cons five_pre nil).
  unfold roman_digit.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof.
  pre_process.
  assert (digit_pre = 4) by lia.
  subst digit_pre.
  Exists (cons one_pre (cons five_pre nil)).
  unfold roman_digit.
  replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
  rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof.
  pre_process.
  assert (digit_pre = 3) by lia.
  subst digit_pre.
  Exists (cons one_pre (cons one_pre (cons one_pre nil))).
  unfold roman_digit.
  replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
  replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
  repeat rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof.
  pre_process.
  assert (digit_pre = 2) by lia.
  subst digit_pre.
  Exists (cons one_pre (cons one_pre nil)).
  unfold roman_digit.
  replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
  rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  pre_process.
  assert (digit_pre = 1) by lia.
  subst digit_pre.
  Exists (cons one_pre nil).
  unfold roman_digit.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  pre_process.
  assert (digit_pre = 0) by lia.
  subst digit_pre.
  Exists (@nil Z).
  unfold roman_digit.
  rewrite app_nil_r.
  simpl.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try (entailer!; reflexivity); try (entailer!; simpl; lia).
Qed.

Lemma proof_of_append_roman_thousand_return_wit_1 : append_roman_thousand_return_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  1: cancel.
  all: unfold roman_thousand, roman_thousand_list; simpl; lia.
Qed.

Lemma proof_of_append_roman_thousand_return_wit_2 : append_roman_thousand_return_wit_2.
Proof.
  pre_process.
  Exists (cons 109 nil).
  split_pure_spatial.
  1: cancel.
  all: unfold roman_thousand, roman_thousand_list; simpl; lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof.
  pre_process.
  Exists (app (roman_prefix2_list number_pre) chunk_3). Exists retval_5.
  split_pure_spatial.
  - cancel.
  - unfold problem_156_spec, roman_output_list.
    split_pures.
    + intros k Hk.
      unfold roman_digit in H0.
      subst chunk_3.
      rewrite Zlength_app in Hk.
      destruct (Z_lt_ge_dec k (Zlength (roman_prefix2_list number_pre))).
      * rewrite app_Znth1 by lia.
        unfold roman_prefix2_list, roman_prefix1_list, roman_thousand_list.
        destruct (Z.eqb number_pre 1000); simpl; lia.
      * rewrite app_Znth2 by lia.
        destruct ((number_pre mod 10)); simpl in *; lia.
    + lia.
    + exact H2.
    + unfold roman_digit in H0. subst chunk_3. rewrite Zlength_app. lia.
    + split; [lia|].
      unfold roman_digit in H0. subst chunk_3. reflexivity.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure : p156_int_to_mini_romank_partial_solve_wit_3_pure.
Proof.
  pre_process.
  unfold roman_thousand in *.
  subst prefix.
  unfold roman_thousand_list.
  split_pures; simpl; lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure : p156_int_to_mini_romank_partial_solve_wit_4_pure.
Proof.
  pre_process.
  unfold roman_digit in *.
  subst chunk.
  unfold roman_prefix1_list.
  split_pures; simpl; lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure : p156_int_to_mini_romank_partial_solve_wit_5_pure.
Proof.
  pre_process.
  unfold roman_digit in *.
  subst chunk.
  unfold roman_prefix2_list.
  split_pures; simpl; lia.
Qed.
