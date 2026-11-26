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
From SimpleC.EE.CAV.verify_20260618_22283828947_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p156_int_to_mini_romank.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof.
  pre_process.
  Exists [one_pre; ten_pre].
  assert (digit_pre = 9) by lia.
  subst digit_pre.
  unfold roman_digit, roman_digit_list.
  replace (((pos_pre + 1) + 1)) with (pos_pre + 2) by lia.
  rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof.
  pre_process.
  subst digit_pre.
  Exists [five_pre; one_pre; one_pre; one_pre].
  unfold roman_digit, roman_digit_list.
  replace ((((pos_pre + 1) + 1) + 1) + 1) with (pos_pre + 4) by lia.
  replace ((pos_pre + 3) + 1) with (pos_pre + 4) by lia.
  repeat rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof.
  pre_process.
  subst digit_pre.
  Exists [five_pre; one_pre; one_pre].
  unfold roman_digit, roman_digit_list.
  replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
  replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
  repeat rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof.
  pre_process.
  subst digit_pre.
  Exists [five_pre; one_pre].
  unfold roman_digit, roman_digit_list.
  replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
  rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  pre_process.
  subst digit_pre.
  Exists [five_pre].
  unfold roman_digit, roman_digit_list.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof.
  pre_process.
  subst digit_pre.
  Exists [one_pre; five_pre].
  unfold roman_digit, roman_digit_list.
  replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
  rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof.
  pre_process.
  subst digit_pre.
  Exists [one_pre; one_pre; one_pre].
  unfold roman_digit, roman_digit_list.
  replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
  replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
  repeat rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof.
  pre_process.
  subst digit_pre.
  Exists [one_pre; one_pre].
  unfold roman_digit, roman_digit_list.
  replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
  rewrite <- app_assoc.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  pre_process.
  subst digit_pre.
  Exists [one_pre].
  unfold roman_digit, roman_digit_list.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  pre_process.
  subst digit_pre.
  Exists [].
  split_pure_spatial.
  - rewrite app_nil_r.
    cancel (CharArray.full out_pre pos_pre prefix).
    cancel (CharArray.undef_seg out_pre pos_pre cap).
  - unfold roman_digit, roman_digit_list.
    simpl.
    split_pures.
    + entailer!.
    + entailer!.
    + entailer!.
    + replace (Zlength ([] : list Z)) with 0 by reflexivity.
      entailer!.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_1 : p156_int_to_mini_romank_entail_wit_1_1.
Proof.
  pre_process.
  subst number_pre.
  unfold roman_thousand_list.
  simpl.
  entailer!.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_2 : p156_int_to_mini_romank_entail_wit_1_2.
Proof.
  pre_process.
  apply Z.eqb_neq in H.
  unfold roman_thousand_list.
  rewrite H.
  rewrite CharArray.full_empty.
  sep_apply CharArray.undef_full_to_undef_seg.
  entailer!.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_2 : p156_int_to_mini_romank_entail_wit_2.
Proof.
  pre_process.
  subst number.
  unfold roman_digit in H.
  subst chunk.
  unfold roman_prefix1_list.
  entailer!.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_3 : p156_int_to_mini_romank_entail_wit_3.
Proof.
  pre_process.
  subst number.
  unfold roman_digit in H.
  subst chunk.
  unfold roman_prefix2_list.
  entailer!.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_4 : p156_int_to_mini_romank_entail_wit_4.
Proof.
  pre_process.
  subst number.
  unfold roman_digit in H.
  subst chunk.
  unfold roman_output_list.
  entailer!.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_5 : p156_int_to_mini_romank_entail_wit_5.
Proof.
  pre_process.
  subst number.
  split_pure_spatial.
  - cancel (CharArray.full out (k + 1) (app (roman_output_list original) [0])).
    cancel (CharArray.undef_seg out (k + 1) 64).
  - split_pures; try lia.
    + intros i Hi.
      assert (Hdigit_nonzero:
                forall d one ten five,
                  0 <= d <= 9 ->
                  0 < one -> 0 < ten -> 0 < five ->
                  forall j,
                    0 <= j < Zlength (roman_digit_list one ten five d) ->
                    Znth j (roman_digit_list one ten five d) 0 <> 0).
      {
        intros d one ten five Hd Hone Hten Hfive j Hj.
        assert (Hdcase :
                  d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/
                  d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) by lia.
        destruct Hdcase as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]];
          simpl in Hj |- *; try lia.
        all: assert (Hjcase : j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia;
          destruct Hjcase as [-> | [-> | [-> | ->]]]; simpl; lia.
      }
      unfold roman_output_list, roman_prefix2_list, roman_prefix1_list.
      destruct (Z.eq_dec original 1000) as [-> | Hneq].
      * simpl in Hi |- *.
        assert (i = 0) by lia.
        subst i.
        simpl.
        lia.
      * apply Z.eqb_neq in Hneq.
        rewrite Hneq in Hi |- *.
        simpl in Hi |- *.
        assert (Hh : 0 <= (original ÷ 100) % 10 <= 9) by lia.
        assert (Ht' : 0 <= (original ÷ 10) % 10 <= 9) by lia.
        assert (Ho' : 0 <= original % 10 <= 9) by lia.
        rewrite Zlength_app in Hi.
        rewrite Zlength_app in Hi.
        destruct (Z_lt_ge_dec i (Zlength (roman_digit_list 99 109 100 ((original ÷ 100) % 10)))) as [Hi1 | Hi1].
        -- repeat rewrite app_Znth1 by lia.
           eapply Hdigit_nonzero; try lia.
        -- repeat rewrite app_Znth2 by lia.
           destruct (Z_lt_ge_dec (i - Zlength (roman_digit_list 99 109 100 ((original ÷ 100) % 10))))
                                (Zlength (roman_digit_list 120 99 108 ((original ÷ 10) % 10)))) as [Hi2 | Hi2].
           ++ rewrite app_Znth1 by lia.
              eapply Hdigit_nonzero; try lia.
           ++ rewrite app_Znth2 by lia.
              eapply Hdigit_nonzero; try lia.
    + unfold problem_156_spec.
      split; [lia | reflexivity].
Qed.

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof.
  pre_process.
  subst number.
  Exists (roman_output_list original), k_2.
  entailer!.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure : p156_int_to_mini_romank_partial_solve_wit_3_pure.
Proof.
  pre_process.
  split_pures; lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure : p156_int_to_mini_romank_partial_solve_wit_4_pure.
Proof.
  pre_process.
  split_pures; lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure : p156_int_to_mini_romank_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures; lia.
Qed.
