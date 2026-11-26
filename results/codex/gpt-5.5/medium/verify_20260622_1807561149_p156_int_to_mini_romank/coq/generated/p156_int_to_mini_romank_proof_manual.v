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
From SimpleC.EE.CAV.verify_20260622_1807561149_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat rewrite Zlength_cons.
      rewrite Zlength_nil.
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
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat rewrite Zlength_cons.
      rewrite Zlength_nil.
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
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat rewrite Zlength_cons.
      rewrite Zlength_nil.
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
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat rewrite Zlength_cons.
      rewrite Zlength_nil.
      lia.
Qed. 

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  pre_process.
  Exists (five_pre :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out_pre (pos_pre + 1) (prefix ++ five_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 1) cap).
  - split_pures.
    + dump_pre_spatial.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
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
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat rewrite Zlength_cons.
      rewrite Zlength_nil.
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
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat rewrite Zlength_cons.
      rewrite Zlength_nil.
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
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat rewrite Zlength_cons.
      rewrite Zlength_nil.
      lia.
Qed. 

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  pre_process.
  Exists (one_pre :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out_pre (pos_pre + 1) (prefix ++ one_pre :: nil)).
    cancel (CharArray.undef_seg out_pre (pos_pre + 1) cap).
  - split_pures.
    + dump_pre_spatial.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_cons, Zlength_nil.
      lia.
Qed. 

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  pre_process.
  Exists nil.
  split_pure_spatial.
  - rewrite app_nil_r.
    cancel (CharArray.full out_pre pos_pre prefix).
    cancel (CharArray.undef_seg out_pre pos_pre cap).
  - split_pures.
    + dump_pre_spatial.
      subst digit_pre.
      unfold roman_digit, roman_digit_list.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst digit_pre.
      rewrite Zlength_nil.
      lia.
Qed. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_1 : p156_int_to_mini_romank_entail_wit_1_1.
Proof.
  pre_process.
  unfold roman_thousand_list.
  rewrite H.
  simpl.
  rewrite (CharArray.full_unfold retval 1 nil 109).
  rewrite (CharArray.seg_empty retval 1 1).
  split_pure_spatial.
  - replace (retval + 0 * sizeof(CHAR)) with (retval + 0) by lia.
    cancel (((retval + 0) # Char  |-> 109)).
    cancel (CharArray.undef_seg retval 1 64).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial. reflexivity.
Qed. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_2 : p156_int_to_mini_romank_entail_wit_1_2.
Proof.
  pre_process.
  unfold roman_thousand_list.
  destruct (Z.eqb_spec number_pre 1000); [lia | simpl].
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval 64).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 64).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_nil.
      reflexivity.
    + dump_pre_spatial. reflexivity.
Qed. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_2 : p156_int_to_mini_romank_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full out k (roman_thousand_list number_pre)).
    cancel (CharArray.undef_seg out k 64).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. subst number. reflexivity.
    + dump_pre_spatial.
      subst number.
      pose proof (Z.quot_pos number_pre 100 ltac:(lia) ltac:(lia)) as Hq.
      pose proof (Z.rem_bound_pos (number_pre ÷ 100) 10 Hq ltac:(lia)) as Hr.
      lia.
    + dump_pre_spatial.
      subst number.
      pose proof (Z.quot_pos number_pre 100 ltac:(lia) ltac:(lia)) as Hq.
      pose proof (Z.rem_bound_pos (number_pre ÷ 100) 10 Hq ltac:(lia)) as Hr.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_3 : p156_int_to_mini_romank_entail_wit_3.
Proof.
  pre_process.
  unfold roman_digit in H.
  assert (Hchunk_len : Zlength chunk <= 4).
  {
    rewrite H.
    unfold roman_digit_list.
    destruct h as [|p|p].
    - simpl; rewrite Zlength_nil; lia.
    - simpl;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; try lia;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; try lia;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; try lia;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; lia.
    - simpl; rewrite Zlength_nil; lia.
  }
  assert (Hth_len : Zlength (roman_thousand_list number_pre) <= 1).
  {
    unfold roman_thousand_list.
    destruct (Z.eqb number_pre 1000); simpl;
      repeat rewrite Zlength_cons; try rewrite Zlength_nil; lia.
  }
  assert (Hh_math : h = (number_pre / 100) mod 10).
  {
    rewrite H6.
    rewrite zdiv_equiv by lia.
    rewrite Z.rem_mod by lia.
    assert (0 <= number_pre / 100) as Hdiv by (apply Z.div_pos; lia).
    rewrite Z.abs_eq by lia.
    change (Z.abs 10) with 10.
    destruct (Z.eq_dec (number_pre / 100) 0) as [Hz | Hz].
    - rewrite Hz. simpl. rewrite Z.mod_0_l by lia. reflexivity.
    - rewrite Z.sgn_pos by lia. lia.
  }
  unfold roman_prefix1_list.
  rewrite <- Hh_math.
  rewrite H.
  split_pure_spatial.
  - cancel (CharArray.full out retval (roman_thousand_list number_pre ++ roman_digit_list 99 109 100 h)).
    cancel (CharArray.undef_seg out retval 64).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app.
      rewrite <- H.
      lia.
Qed. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_4 : p156_int_to_mini_romank_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full out k (roman_prefix1_list number_pre)).
    cancel (CharArray.undef_seg out k 64).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. subst number. reflexivity.
    + dump_pre_spatial.
      subst number.
      pose proof (Z.quot_pos number_pre 10 ltac:(lia) ltac:(lia)) as Hq.
      pose proof (Z.rem_bound_pos (number_pre ÷ 10) 10 Hq ltac:(lia)) as Hr.
      lia.
    + dump_pre_spatial.
      subst number.
      pose proof (Z.quot_pos number_pre 10 ltac:(lia) ltac:(lia)) as Hq.
      pose proof (Z.rem_bound_pos (number_pre ÷ 10) 10 Hq ltac:(lia)) as Hr.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_5 : p156_int_to_mini_romank_entail_wit_5.
Proof.
  pre_process.
  unfold roman_digit in H.
  assert (Hchunk_len : Zlength chunk <= 4).
  {
    rewrite H.
    unfold roman_digit_list.
    destruct t as [|p|p].
    - simpl; rewrite Zlength_nil; lia.
    - simpl;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; try lia;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; try lia;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; try lia;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; lia.
    - simpl; rewrite Zlength_nil; lia.
  }
  assert (Hth_len : Zlength (roman_thousand_list number_pre) <= 1).
  {
    unfold roman_thousand_list.
    destruct (Z.eqb number_pre 1000); simpl;
      repeat rewrite Zlength_cons; try rewrite Zlength_nil; lia.
  }
  assert (Hhund_len : Zlength (roman_digit_list 99 109 100 h) <= 4).
  {
    unfold roman_digit_list.
    destruct h as [|p|p].
    - simpl; rewrite Zlength_nil; lia.
    - simpl;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; try lia;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; try lia;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; try lia;
      destruct p; simpl; repeat rewrite Zlength_cons; try rewrite Zlength_nil; lia.
    - simpl; rewrite Zlength_nil; lia.
  }
  assert (Hprefix1_len : Zlength (roman_prefix1_list number_pre) <= 5).
  {
    unfold roman_prefix1_list.
    rewrite Zlength_app.
    assert (Hh_math : h = (number_pre / 100) mod 10).
    {
      rewrite H6.
      rewrite zdiv_equiv by lia.
      rewrite Z.rem_mod by lia.
      assert (0 <= number_pre / 100) as Hdiv by (apply Z.div_pos; lia).
      rewrite Z.abs_eq by lia.
      change (Z.abs 10) with 10.
      destruct (Z.eq_dec (number_pre / 100) 0) as [Hz | Hz].
      - rewrite Hz. simpl. rewrite Z.mod_0_l by lia. reflexivity.
      - rewrite Z.sgn_pos by lia. lia.
    }
    rewrite <- Hh_math.
    lia.
  }
  assert (Ht_math : t = (number_pre / 10) mod 10).
  {
    rewrite H9.
    rewrite zdiv_equiv by lia.
    rewrite Z.rem_mod by lia.
    assert (0 <= number_pre / 10) as Hdiv by (apply Z.div_pos; lia).
    rewrite Z.abs_eq by lia.
    change (Z.abs 10) with 10.
    destruct (Z.eq_dec (number_pre / 10) 0) as [Hz | Hz].
    - rewrite Hz. simpl. rewrite Z.mod_0_l by lia. reflexivity.
    - rewrite Z.sgn_pos by lia. lia.
  }
  unfold roman_prefix2_list.
  rewrite <- Ht_math.
  rewrite H.
  split_pure_spatial.
  - cancel (CharArray.full out retval (roman_prefix1_list number_pre ++ roman_digit_list 120 99 108 t)).
    cancel (CharArray.undef_seg out retval 64).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app.
      rewrite <- H.
      lia.
Qed. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_6 : p156_int_to_mini_romank_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full out k (roman_prefix2_list number_pre)).
    cancel (CharArray.undef_seg out k 64).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. subst number. reflexivity.
    + dump_pre_spatial.
      subst number.
      pose proof (Z.rem_bound_pos number_pre 10 ltac:(lia) ltac:(lia)) as Hr.
      lia.
    + dump_pre_spatial.
      subst number.
      pose proof (Z.rem_bound_pos number_pre 10 ltac:(lia) ltac:(lia)) as Hr.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_7 : p156_int_to_mini_romank_entail_wit_7.
Proof.
  pre_process.
  unfold roman_digit in H.
  assert (Ho_math : o = number_pre mod 10).
  {
    rewrite H12.
    rewrite Z.rem_mod by lia.
    rewrite Z.abs_eq by lia.
    change (Z.abs 10) with 10.
    destruct (Z.eq_dec number_pre 0) as [Hz | Hz].
    - lia.
    - rewrite Z.sgn_pos by lia. lia.
  }
  unfold roman_output_list.
  rewrite <- Ho_math.
  rewrite H.
  split_pure_spatial.
  - cancel (CharArray.full out retval (roman_prefix2_list number_pre ++ roman_digit_list 105 120 118 o)).
    cancel (CharArray.undef_seg out retval 64).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite Zlength_app.
      rewrite <- H.
      lia.
Qed. 

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof.
  pre_process.
  Exists (roman_output_list number_pre) k_2.
  split_pure_spatial.
  - cancel (CharArray.full out (k_2 + 1) (roman_output_list number_pre ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (k_2 + 1) 64).
  - assert (Happ_nonzero :
        forall (l1 l2 : list Z) (i : Z),
          (forall j, 0 <= j < Zlength l1 -> Znth j l1 0 <> 0) ->
          (forall j, 0 <= j < Zlength l2 -> Znth j l2 0 <> 0) ->
          0 <= i < Zlength (l1 ++ l2) ->
          Znth i (l1 ++ l2) 0 <> 0).
    {
      intros l1 l2 i Hleft Hright Hi.
      rewrite Zlength_app in Hi.
      destruct (Z_lt_ge_dec i (Zlength l1)).
      - rewrite app_Znth1 by lia.
        apply Hleft; lia.
      - rewrite app_Znth2 by lia.
        apply Hright; lia.
    }
    assert (Hdigit_nonzero :
        forall one ten five d i,
          one <> 0 -> ten <> 0 -> five <> 0 ->
          0 <= d <= 9 ->
          0 <= i < Zlength (roman_digit_list one ten five d) ->
          Znth i (roman_digit_list one ten five d) 0 <> 0).
    {
      intros one ten five d i Hone Hten Hfive Hd Hi.
      assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/
              d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) by lia.
      repeat match goal with
      | Hd' : _ \/ _ |- _ => destruct Hd' as [Hd' | Hd']
      end; subst d; unfold roman_digit_list in *;
        repeat rewrite Zlength_cons in *; try rewrite Zlength_nil in *;
        try lia;
        assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia;
        repeat match goal with
        | Hi' : _ \/ _ |- _ => destruct Hi' as [Hi' | Hi']
        end; subst i; unfold Znth; simpl; lia.
    }
    assert (Hthousand_nonzero :
        forall i,
          0 <= i < Zlength (roman_thousand_list number_pre) ->
          Znth i (roman_thousand_list number_pre) 0 <> 0).
    {
      intros i Hi.
      unfold roman_thousand_list in *.
      destruct (Z.eqb number_pre 1000);
        repeat rewrite Zlength_cons in *; try rewrite Zlength_nil in *;
        try lia;
        assert (i = 0) by lia;
        subst i; unfold Znth; simpl; lia.
    }
    split_pures.
    + dump_pre_spatial.
      intros i Hi.
      unfold roman_output_list, roman_prefix2_list, roman_prefix1_list.
      unfold roman_output_list, roman_prefix2_list, roman_prefix1_list in H13.
      rewrite H13 in Hi.
      eapply Happ_nonzero.
      * intros j Hj.
        eapply Happ_nonzero.
        -- intros j1 Hj1.
           eapply Happ_nonzero.
           ++ intros j2 Hj2.
              apply Hthousand_nonzero; exact Hj2.
           ++ intros j2 Hj2.
              eapply Hdigit_nonzero; try lia.
              pose proof (Z.mod_pos_bound (number_pre / 100) 10 ltac:(lia)).
              lia.
           ++ exact Hj1.
        -- intros j1 Hj1.
           eapply Hdigit_nonzero; try lia.
           pose proof (Z.mod_pos_bound (number_pre / 10) 10 ltac:(lia)).
           lia.
        -- exact Hj.
      * intros j Hj.
        eapply Hdigit_nonzero; try lia.
        pose proof (Z.mod_pos_bound number_pre 10 ltac:(lia)).
        lia.
      * exact Hi.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. symmetry. assumption.
    + dump_pre_spatial.
      unfold problem_156_spec.
      split; [lia | reflexivity].
Qed. 
