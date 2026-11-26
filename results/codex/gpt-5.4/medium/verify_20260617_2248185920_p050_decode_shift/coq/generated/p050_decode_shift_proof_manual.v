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
From SimpleC.EE.CAV.verify_20260617_2248185920_p050_decode_shift Require Import p050_decode_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p050_decode_shift.
Local Open Scope sac.

Lemma proof_of_encode_shift_safety_wit_4 : encode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
  {
    unfold problem_50_pre, lower_char in H6.
    rewrite app_Znth1 by (rewrite H5; simpl; lia).
    apply H6; lia.
  }
  assert (Hrem : 0 <= ((((Znth i (app l (cons 0 nil)) 0) + 5) - 97) % 26) < 26).
  {
    apply Z.rem_bound_pos; lia.
  }
  entailer!.
Qed.

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
  {
    unfold problem_50_pre, lower_char in H6.
    rewrite app_Znth1 by (rewrite H5; simpl; lia).
    apply H6; lia.
  }
  entailer!.
Qed.

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
  {
    unfold problem_50_pre, lower_char in H6.
    rewrite app_Znth1 by (rewrite H5; simpl; lia).
    apply H6; lia.
  }
  entailer!.
Qed.

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  rewrite (CharArray.full_empty retval 0).
  entailer!.
Qed.

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (signed_last_nbits ((((((Znth i (app l (cons 0 nil)) 0) + 5) - 97) % 26) + 97)) 8) nil)).
  entailer!.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by (rewrite H9; lia). apply H12. lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H9; lia).
      rewrite H9.
      replace (i - i) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
      {
        unfold problem_50_pre, lower_char in H7.
        rewrite app_Znth1 by (rewrite H6; simpl; lia).
        apply H7; lia.
      }
      assert (Hrem : 0 <= ((((Znth i (app l (cons 0 nil)) 0) + 5) - 97) % 26) < 26).
      {
        apply Z.rem_bound_pos; lia.
      }
      rewrite signed_last_nbits_eq by lia.
      unfold encode_shift_char.
      rewrite app_Znth1 by (rewrite H6; simpl; lia).
      reflexivity.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by (rewrite H9; lia). apply H11. lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H9; lia).
      rewrite H9.
      replace (i - i) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
      {
        unfold problem_50_pre, lower_char in H7.
        rewrite app_Znth1 by (rewrite H6; simpl; lia).
        apply H7; lia.
      }
      assert (Hrem : 0 <= ((((Znth i (app l (cons 0 nil)) 0) + 5) - 97) % 26) < 26).
      {
        apply Z.rem_bound_pos; lia.
      }
      rewrite signed_last_nbits_eq by lia.
      assert (0 < ((((Znth i (app l (cons 0 nil)) 0) + 5) - 97) % 26) + 97) by lia.
      lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  entailer!.
  - rewrite Hi. cancel.
  - unfold problem_50_encode_spec.
    split.
    + rewrite H6. exact Hi.
    + intros k Hk. rewrite H6 in Hk. rewrite <- Hi in Hk. apply H12. exact Hk.
  - intros k Hk. rewrite <- Hi in Hk. apply H11. exact Hk.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
  {
    unfold problem_50_pre, lower_char in H6.
    rewrite app_Znth1 by (rewrite H5; simpl; lia).
    apply H6; lia.
  }
  assert (Hrem : 0 <= ((((Znth i (app l (cons 0 nil)) 0) + 21) - 97) % 26) < 26).
  {
    apply Z.rem_bound_pos; lia.
  }
  entailer!.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
  {
    unfold problem_50_pre, lower_char in H6.
    rewrite app_Znth1 by (rewrite H5; simpl; lia).
    apply H6; lia.
  }
  entailer!.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
  {
    unfold problem_50_pre, lower_char in H6.
    rewrite app_Znth1 by (rewrite H5; simpl; lia).
    apply H6; lia.
  }
  entailer!.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  rewrite (CharArray.full_empty retval 0).
  entailer!.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (signed_last_nbits ((((((Znth i (app l (cons 0 nil)) 0) + 21) - 97) % 26) + 97)) 8) nil)).
  entailer!.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by (rewrite H9; lia). apply H12. lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H9; lia).
      rewrite H9.
      replace (i - i) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
      {
        unfold problem_50_pre, lower_char in H7.
        rewrite app_Znth1 by (rewrite H6; simpl; lia).
        apply H7; lia.
      }
      assert (Hrem : 0 <= ((((Znth i (app l (cons 0 nil)) 0) + 21) - 97) % 26) < 26).
      {
        apply Z.rem_bound_pos; lia.
      }
      rewrite signed_last_nbits_eq by lia.
      unfold decode_shift_char.
      rewrite app_Znth1 by (rewrite H6; simpl; lia).
      reflexivity.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by (rewrite H9; lia). apply H11. lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H9; lia).
      rewrite H9.
      replace (i - i) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      assert (Hchar : 97 <= Znth i (app l (cons 0 nil)) 0 <= 122).
      {
        unfold problem_50_pre, lower_char in H7.
        rewrite app_Znth1 by (rewrite H6; simpl; lia).
        apply H7; lia.
      }
      assert (Hrem : 0 <= ((((Znth i (app l (cons 0 nil)) 0) + 21) - 97) % 26) < 26).
      {
        apply Z.rem_bound_pos; lia.
      }
      rewrite signed_last_nbits_eq by lia.
      assert (0 < ((((Znth i (app l (cons 0 nil)) 0) + 21) - 97) % 26) + 97) by lia.
      lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  entailer!.
  - rewrite Hi. cancel.
  - unfold problem_50_decode_spec, problem_50_spec.
    split.
    + rewrite H6. exact Hi.
    + intros k Hk. rewrite H6 in Hk. rewrite <- Hi in Hk. apply H12. exact Hk.
  - intros k Hk. rewrite <- Hi in Hk. apply H11. exact Hk.
Qed.
