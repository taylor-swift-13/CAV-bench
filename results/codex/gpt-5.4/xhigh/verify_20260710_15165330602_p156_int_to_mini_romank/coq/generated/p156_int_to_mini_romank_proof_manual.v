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
From SimpleC.EE.CAV.verify_20260710_15165330602_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof.
  pre_process.
  Exists (one_pre :: ten_pre :: nil).
  split_pure_spatial.
  - replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
    rewrite <- app_assoc.
    simpl.
    cancel (CharArray.full out_pre (pos_pre + 2) (prefix ++ one_pre :: ten_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 2) cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 9) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite !Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof.
  pre_process.
  Exists (five_pre :: one_pre :: one_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace ((((pos_pre + 1) + 1) + 1) + 1) with (pos_pre + 4) by lia.
    replace ((pos_pre + 3) + 1) with (pos_pre + 4) by lia.
    repeat rewrite <- app_assoc.
    simpl.
    cancel (CharArray.full out_pre (pos_pre + 4) (prefix ++ five_pre :: one_pre :: one_pre :: one_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 4) cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 8) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite !Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof.
  pre_process.
  Exists (five_pre :: one_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
    replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
    repeat rewrite <- app_assoc.
    simpl.
    cancel (CharArray.full out_pre (pos_pre + 3) (prefix ++ five_pre :: one_pre :: one_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 3) cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 7) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite !Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof.
  pre_process.
  Exists (five_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
    rewrite <- app_assoc.
    simpl.
    cancel (CharArray.full out_pre (pos_pre + 2) (prefix ++ five_pre :: one_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 2) cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 6) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite !Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  pre_process.
  Exists (five_pre :: nil).
  split_pure_spatial.
  - simpl.
    cancel (CharArray.full out_pre (pos_pre + 1) (prefix ++ five_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 1) cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 5) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof.
  pre_process.
  Exists (one_pre :: five_pre :: nil).
  split_pure_spatial.
  - replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
    rewrite <- app_assoc.
    simpl.
    cancel (CharArray.full out_pre (pos_pre + 2) (prefix ++ one_pre :: five_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 2) cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 4) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite !Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof.
  pre_process.
  Exists (one_pre :: one_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
    replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
    repeat rewrite <- app_assoc.
    simpl.
    cancel (CharArray.full out_pre (pos_pre + 3) (prefix ++ one_pre :: one_pre :: one_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 3) cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 3) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite !Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof.
  pre_process.
  Exists (one_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
    rewrite <- app_assoc.
    simpl.
    cancel (CharArray.full out_pre (pos_pre + 2) (prefix ++ one_pre :: one_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 2) cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 2) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite !Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  pre_process.
  Exists (one_pre :: nil).
  split_pure_spatial.
  - simpl.
    cancel (CharArray.full out_pre (pos_pre + 1) (prefix ++ one_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 1) cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 1) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - rewrite app_nil_r.
    cancel (CharArray.full out_pre pos_pre prefix).
    cancel (CharArray.undef_seg out_pre pos_pre cap).
  - split_pures.
    + dump_pre_spatial.
      assert (digit_pre = 0) by lia.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_nil.
      lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_1 : p156_int_to_mini_romank_entail_wit_1_1.
Proof.
  pre_process.
  sep_apply CharArray.undef_full_to_undef_seg.
  assert (Hnil : roman_thousand_list number_pre = nil).
  {
    unfold roman_thousand_list.
    destruct (Z.eqb_spec number_pre 1000); [lia | reflexivity].
  }
  pose proof (Z.quot_pos number_pre 100 ltac:(lia) ltac:(lia)) as Hhund_quot.
  pose proof (Z.rem_bound_pos (number_pre ÷ 100) 10 Hhund_quot ltac:(lia)) as Hhund_mod.
  rewrite Hnil.
  rewrite CharArray.full_empty.
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 64).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_nil.
      lia.
    + dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_2 : p156_int_to_mini_romank_entail_wit_1_2.
Proof.
  pre_process.
  pose proof (Z.quot_pos number_pre 100 ltac:(lia) ltac:(lia)) as Hhund_quot.
  pose proof (Z.rem_bound_pos (number_pre ÷ 100) 10 Hhund_quot ltac:(lia)) as Hhund_mod.
  split_pure_spatial.
  - unfold roman_thousand_list.
    destruct (Z.eqb_spec number_pre 1000); [| lia].
    rewrite CharArray.full_unfold.
    replace (retval + 0 * sizeof (CHAR)) with retval by lia.
    replace (0 + 1) with 1 by lia.
    rewrite CharArray.seg_empty.
    cancel (retval # Char |-> 109).
    cancel (CharArray.undef_seg retval 1 64).
    apply coq_prop_andp_right; [cancel emp | auto].
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold roman_thousand_list.
      destruct (Z.eqb_spec number_pre 1000); [| lia].
      rewrite Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_2 : p156_int_to_mini_romank_entail_wit_2.
Proof.
  pre_process.
  subst h.
  pose proof (Z.quot_pos number_pre 10 ltac:(lia) ltac:(lia)) as Htens_quot.
  pose proof (Z.rem_bound_pos (number_pre ÷ 10) 10 Htens_quot ltac:(lia)) as Htens_mod.
  pose proof (Z.quot_pos number_pre 100 ltac:(lia) ltac:(lia)) as Hhund_quot.
  assert (Hhund_div : number_pre ÷ 100 = number_pre / 100) by
    (apply Z.quot_div_nonneg; lia).
  assert (Hhund_bridge : (number_pre ÷ 100) % 10 = (number_pre / 100) mod 10).
  {
    rewrite Hhund_div.
    apply Z.rem_mod_nonneg.
    - rewrite <- Hhund_div.
      exact Hhund_quot.
    - lia.
  }
  assert (Hthousand_len_le_1 : Zlength (roman_thousand_list number_pre) <= 1).
  {
    unfold roman_thousand_list.
    destruct (Z.eqb_spec number_pre 1000).
    - rewrite Zlength_cons, Zlength_nil.
      lia.
    - rewrite Zlength_nil.
      lia.
  }
  assert
    (Hhund_digit_len_le_4 :
      Zlength (roman_digit_list 99 109 100 ((number_pre ÷ 100) % 10)) <= 4).
  {
    assert
      (Hcases :
        ((number_pre ÷ 100) % 10) = 0 \/
        ((number_pre ÷ 100) % 10) = 1 \/
        ((number_pre ÷ 100) % 10) = 2 \/
        ((number_pre ÷ 100) % 10) = 3 \/
        ((number_pre ÷ 100) % 10) = 4 \/
        ((number_pre ÷ 100) % 10) = 5 \/
        ((number_pre ÷ 100) % 10) = 6 \/
        ((number_pre ÷ 100) % 10) = 7 \/
        ((number_pre ÷ 100) % 10) = 8 \/
        ((number_pre ÷ 100) % 10) = 9) by lia.
    destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]];
      unfold roman_digit_list; cbn; rewrite ?Zlength_nil, ?Zlength_cons; lia.
  }
  unfold roman_digit in H.
  subst chunk.
  unfold roman_prefix1_list.
  split_pure_spatial.
  - rewrite <- Hhund_bridge.
    cancel (CharArray.full out retval
      (roman_thousand_list number_pre ++
       roman_digit_list 99 109 100 ((number_pre ÷ 100) % 10))).
    cancel (CharArray.undef_seg out retval 64).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      exact (proj1 Htens_mod).
    + dump_pre_spatial.
      pose proof (proj2 Htens_mod).
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite <- Hhund_bridge.
      rewrite Zlength_app.
      rewrite H10.
      lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_3 : p156_int_to_mini_romank_entail_wit_3.
Proof.
  pre_process.
  subst t.
  pose proof (Z.rem_bound_pos number_pre 10 ltac:(lia) ltac:(lia)) as Hones_mod.
  pose proof (Z.quot_pos number_pre 10 ltac:(lia) ltac:(lia)) as Htens_quot.
  assert (Htens_div : number_pre ÷ 10 = number_pre / 10) by
    (apply Z.quot_div_nonneg; lia).
  assert (Htens_bridge : (number_pre ÷ 10) % 10 = (number_pre / 10) mod 10).
  {
    rewrite Htens_div.
    apply Z.rem_mod_nonneg.
    - rewrite <- Htens_div.
      exact Htens_quot.
    - lia.
  }
  pose proof (Z.quot_pos number_pre 100 ltac:(lia) ltac:(lia)) as Hhund_quot.
  assert (Hhund_div : number_pre ÷ 100 = number_pre / 100) by
    (apply Z.quot_div_nonneg; lia).
  rewrite Hhund_div in Hhund_quot.
  pose proof (Z.mod_pos_bound (number_pre / 100) 10 ltac:(lia)) as Hhund_mod_std.
  assert (Hthousand_len_le_1 : Zlength (roman_thousand_list number_pre) <= 1).
  {
    unfold roman_thousand_list.
    destruct (Z.eqb_spec number_pre 1000).
    - rewrite Zlength_cons, Zlength_nil.
      lia.
    - rewrite Zlength_nil.
      lia.
  }
  assert
    (Hhund_digit_std_len_le_4 :
      Zlength (roman_digit_list 99 109 100 ((number_pre / 100) mod 10)) <= 4).
  {
    assert
      (Hcases :
        ((number_pre / 100) mod 10) = 0 \/
        ((number_pre / 100) mod 10) = 1 \/
        ((number_pre / 100) mod 10) = 2 \/
        ((number_pre / 100) mod 10) = 3 \/
        ((number_pre / 100) mod 10) = 4 \/
        ((number_pre / 100) mod 10) = 5 \/
        ((number_pre / 100) mod 10) = 6 \/
        ((number_pre / 100) mod 10) = 7 \/
        ((number_pre / 100) mod 10) = 8 \/
        ((number_pre / 100) mod 10) = 9) by lia.
    destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]];
      unfold roman_digit_list; cbn; rewrite ?Zlength_nil, ?Zlength_cons; lia.
  }
  assert (Hprefix1_len_le_5 : Zlength (roman_prefix1_list number_pre) <= 5).
  {
    unfold roman_prefix1_list.
    rewrite Zlength_app.
    lia.
  }
  assert
    (Htens_digit_len_le_4 :
      Zlength (roman_digit_list 120 99 108 ((number_pre ÷ 10) % 10)) <= 4).
  {
    assert
      (Hcases :
        ((number_pre ÷ 10) % 10) = 0 \/
        ((number_pre ÷ 10) % 10) = 1 \/
        ((number_pre ÷ 10) % 10) = 2 \/
        ((number_pre ÷ 10) % 10) = 3 \/
        ((number_pre ÷ 10) % 10) = 4 \/
        ((number_pre ÷ 10) % 10) = 5 \/
        ((number_pre ÷ 10) % 10) = 6 \/
        ((number_pre ÷ 10) % 10) = 7 \/
        ((number_pre ÷ 10) % 10) = 8 \/
        ((number_pre ÷ 10) % 10) = 9) by lia.
    destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]];
      unfold roman_digit_list; cbn; rewrite ?Zlength_nil, ?Zlength_cons; lia.
  }
  unfold roman_digit in H.
  subst chunk.
  unfold roman_prefix2_list.
  split_pure_spatial.
  - rewrite <- Htens_bridge.
    cancel (CharArray.full out retval
      (roman_prefix1_list number_pre ++
       roman_digit_list 120 99 108 ((number_pre ÷ 10) % 10))).
    cancel (CharArray.undef_seg out retval 64).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      exact (proj1 Hones_mod).
    + dump_pre_spatial.
      pose proof (proj2 Hones_mod).
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite <- Htens_bridge.
      rewrite Zlength_app.
      rewrite H11.
      lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_4 : p156_int_to_mini_romank_entail_wit_4.
Proof.
  pre_process.
  subst o.
  assert (Hones_bridge : number_pre % 10 = number_pre mod 10).
  {
    apply Z.rem_mod_nonneg; lia.
  }
  unfold roman_digit in H.
  subst chunk.
  unfold roman_output_list.
  split_pure_spatial.
  - rewrite <- Hones_bridge.
    cancel (CharArray.full out retval
      (roman_prefix2_list number_pre ++ roman_digit_list 105 120 118 (number_pre % 10))).
    cancel (CharArray.undef_seg out retval 64).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite <- Hones_bridge.
      rewrite Zlength_app.
      rewrite H12.
      lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof.
  pre_process.
  Exists (roman_output_list number_pre).
  Exists k_2.
  split_pure_spatial.
  - cancel (CharArray.full out (k_2 + 1) (roman_output_list number_pre ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (k_2 + 1) 64).
  - split_pures.
    + dump_pre_spatial.
      intros idx Hidx.
      pose proof (Z.mod_pos_bound (number_pre / 100) 10 ltac:(lia)) as Hhund_range.
      pose proof (Z.mod_pos_bound (number_pre / 10) 10 ltac:(lia)) as Htens_range.
      pose proof (Z.mod_pos_bound number_pre 10 ltac:(lia)) as Hones_range.
      assert (
        Hroman_digit_list_nonzero :
          forall one ten five digit i,
            0 <= digit < 10 ->
            one <> 0 ->
            ten <> 0 ->
            five <> 0 ->
            0 <= i < Zlength (roman_digit_list one ten five digit) ->
            Znth i (roman_digit_list one ten five digit) 0 <> 0).
      {
        intros one ten five digit i Hd Hone Hten Hfive Hi.
        assert (
          Hdigit_cases :
            digit = 0 \/
            digit = 1 \/
            digit = 2 \/
            digit = 3 \/
            digit = 4 \/
            digit = 5 \/
            digit = 6 \/
            digit = 7 \/
            digit = 8 \/
            digit = 9) by lia.
        destruct Hdigit_cases as
          [Hd0 | [Hd1 | [Hd2 | [Hd3 | [Hd4 | [Hd5 | [Hd6 | [Hd7 | [Hd8 | Hd9]]]]]]]]].
        - subst digit.
          unfold roman_digit_list in Hi.
          rewrite Zlength_nil in Hi.
          lia.
        - subst digit.
          unfold roman_digit_list in Hi |- *.
          cbn in Hi |- *.
          assert (Hi0 : i = 0) by lia.
          subst i.
          cbn.
          exact Hone.
        - subst digit.
          unfold roman_digit_list in Hi |- *.
          cbn in Hi |- *.
          assert (Hi_cases : i = 0 \/ i = 1) by lia.
          destruct Hi_cases as [Hi0 | Hi1]; subst i; cbn; auto.
        - subst digit.
          unfold roman_digit_list in Hi |- *.
          cbn in Hi |- *.
          assert (Hi_cases : i = 0 \/ i = 1 \/ i = 2) by lia.
          destruct Hi_cases as [Hi0 | [Hi1 | Hi2]]; subst i; cbn; auto.
        - subst digit.
          unfold roman_digit_list in Hi |- *.
          cbn in Hi |- *.
          assert (Hi_cases : i = 0 \/ i = 1) by lia.
          destruct Hi_cases as [Hi0 | Hi1]; subst i; cbn; auto.
        - subst digit.
          unfold roman_digit_list in Hi |- *.
          cbn in Hi |- *.
          assert (Hi0 : i = 0) by lia.
          subst i.
          cbn.
          exact Hfive.
        - subst digit.
          unfold roman_digit_list in Hi |- *.
          cbn in Hi |- *.
          assert (Hi_cases : i = 0 \/ i = 1) by lia.
          destruct Hi_cases as [Hi0 | Hi1]; subst i; cbn; auto.
        - subst digit.
          unfold roman_digit_list in Hi |- *.
          cbn in Hi |- *.
          assert (Hi_cases : i = 0 \/ i = 1 \/ i = 2) by lia.
          destruct Hi_cases as [Hi0 | [Hi1 | Hi2]]; subst i; cbn; auto.
        - subst digit.
          unfold roman_digit_list in Hi |- *.
          cbn in Hi |- *.
          assert (Hi_cases : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
          destruct Hi_cases as [Hi0 | [Hi1 | [Hi2 | Hi3]]]; subst i; cbn; auto.
        - subst digit.
          unfold roman_digit_list in Hi |- *.
          cbn in Hi |- *.
          assert (Hi_cases : i = 0 \/ i = 1) by lia.
          destruct Hi_cases as [Hi0 | Hi1]; subst i; cbn; auto.
      }
      assert (
        Hthousand_nonzero :
          forall i,
            0 <= i < Zlength (roman_thousand_list number_pre) ->
            Znth i (roman_thousand_list number_pre) 0 <> 0).
      {
        intros i Hi.
        unfold roman_thousand_list in Hi |- *.
        destruct (Z.eqb_spec number_pre 1000).
        - cbn in Hi |- *.
          assert (Hi0 : i = 0) by lia.
          subst i.
          cbn.
          lia.
        - rewrite Zlength_nil in Hi.
          lia.
      }
      assert (Hidx_output : 0 <= idx < Zlength (roman_output_list number_pre)).
      {
        rewrite H6.
        exact Hidx.
      }
      unfold roman_output_list, roman_prefix2_list, roman_prefix1_list in Hidx_output |- *.
      set (l0 := roman_thousand_list number_pre) in *.
      set (l1 := roman_digit_list 99 109 100 ((number_pre / 100) mod 10)) in *.
      set (l2 := roman_digit_list 120 99 108 ((number_pre / 10) mod 10)) in *.
      set (l3 := roman_digit_list 105 120 118 (number_pre mod 10)) in *.
      assert (Hl0_nonzero : forall i, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0).
      {
        intros i Hi.
        subst l0.
        exact (Hthousand_nonzero i Hi).
      }
      assert (Hl1_nonzero : forall i, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0).
      {
        intros i Hi.
        subst l1.
        apply (Hroman_digit_list_nonzero 99 109 100 ((number_pre / 100) mod 10) i);
          try lia.
      }
      assert (Hl2_nonzero : forall i, 0 <= i < Zlength l2 -> Znth i l2 0 <> 0).
      {
        intros i Hi.
        subst l2.
        apply (Hroman_digit_list_nonzero 120 99 108 ((number_pre / 10) mod 10) i);
          try lia.
      }
      assert (Hl3_nonzero : forall i, 0 <= i < Zlength l3 -> Znth i l3 0 <> 0).
      {
        intros i Hi.
        subst l3.
        apply (Hroman_digit_list_nonzero 105 120 118 (number_pre mod 10) i);
          try lia.
      }
      set (l01 := l0 ++ l1) in *.
      set (l012 := l01 ++ l2) in *.
      assert (Hidx_total : 0 <= idx < Zlength (l012 ++ l3)).
      {
        subst l012 l01.
        exact Hidx_output.
      }
      destruct (Z_lt_ge_dec idx (Zlength l012)) as [Hidx_012 | Hidx_012].
      * assert (Hidx_012_range : 0 <= idx < Zlength l012) by lia.
        rewrite app_Znth1 by exact Hidx_012_range.
        subst l012.
        destruct (Z_lt_ge_dec idx (Zlength l01)) as [Hidx_01 | Hidx_01].
        -- assert (Hidx_01_range : 0 <= idx < Zlength l01) by lia.
           rewrite app_Znth1 by exact Hidx_01_range.
           subst l01.
           destruct (Z_lt_ge_dec idx (Zlength l0)) as [Hidx_0 | Hidx_0].
           ++ rewrite app_Znth1 by lia.
              apply Hl0_nonzero.
              lia.
           ++ rewrite app_Znth2 by lia.
              apply Hl1_nonzero.
              rewrite Zlength_app in Hidx_01_range.
              lia.
        -- rewrite app_Znth2 by lia.
           apply Hl2_nonzero.
           rewrite !Zlength_app in Hidx_012_range.
           lia.
      * rewrite app_Znth2 by lia.
        apply Hl3_nonzero.
        subst l012.
        subst l01.
        pose proof (Zlength_nonneg l0).
        pose proof (Zlength_nonneg l1).
        pose proof (Zlength_nonneg l2).
        pose proof (Zlength_nonneg l3).
        rewrite !Zlength_app in Hidx_total, Hidx_012 |- *.
        rewrite Zlength_app in Hidx_total.
        assert (Hlower : 0 <= idx - (Zlength l0 + Zlength l1 + Zlength l2)) by lia.
        assert (Hupper : idx - (Zlength l0 + Zlength l1 + Zlength l2) < Zlength l3) by lia.
        split; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_156_spec.
      split; [lia | reflexivity].
Qed.
