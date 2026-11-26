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
From SimpleC.EE.CAV.verify_20260623_03402519855_p050_decode_shift Require Import p050_decode_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p050_decode_shift.
Local Open Scope sac.

(* ===== encode_shift safety witnesses ===== *)

Lemma proof_of_encode_shift_safety_wit_4 : encode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hrange : 97 <= Znth i l 0 <= 122).
  { unfold problem_50_pre in H5. unfold lower_char in H5.
    apply H5. lia. }
  assert (Hz : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Hnonneg : 0 <= Znth i (l ++ 0 :: nil) 0 + 5 - 97).
  { rewrite Hz. lia. }
  assert (H26pos : 0 < 26) by lia.
  pose proof (Z.rem_bound_pos (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 Hnonneg H26pos) as [Hrem1 Hrem2].
  apply _derivable1_andp_intros.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hrange : 97 <= Znth i l 0 <= 122).
  { unfold problem_50_pre in H5. unfold lower_char in H5.
    apply H5. lia. }
  assert (Hz : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  apply _derivable1_andp_intros.
  - dump_pre_spatial. rewrite Hz. lia.
  - dump_pre_spatial. rewrite Hz. lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hrange : 97 <= Znth i l 0 <= 122).
  { unfold problem_50_pre in H5. unfold lower_char in H5.
    apply H5. lia. }
  assert (Hz : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  apply _derivable1_andp_intros.
  - dump_pre_spatial. rewrite Hz. lia.
  - dump_pre_spatial. rewrite Hz. lia.
Qed.

(* ===== encode_shift entail witnesses ===== *)

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. intros k Hk. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists (app out_l0_2 (cons (signed_last_nbits ((Znth i (app l (cons 0 nil)) 0 + 5 - 97) % 26 + 97) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1)
      (app out_l0_2 (cons (signed_last_nbits ((Znth i (app l (cons 0 nil)) 0 + 5 - 97) % 26 + 97) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H9. lia.
    + dump_pre_spatial. intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H10. lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H9.
        rewrite Z.sub_diag.
        rewrite Znth0_cons.
        assert (Hrange : 97 <= Znth i l 0 <= 122).
        { unfold problem_50_pre in H6. unfold lower_char in H6.
          apply H6. lia. }
        assert (Hz : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
        { rewrite app_Znth1 by lia. reflexivity. }
        assert (Hnonneg : 0 <= Znth i (app l (cons 0 nil)) 0 + 5 - 97).
        { rewrite Hz. lia. }
        assert (H26pos : 0 < 26) by lia.
        pose proof (Z.rem_bound_pos (Znth i (app l (cons 0 nil)) 0 + 5 - 97) 26 Hnonneg H26pos) as [Hrem1 Hrem2].
        rewrite (signed_last_nbits_eq _ 8 ltac:(lia)).
        2: { lia. }
        unfold encode_shift_char.
        rewrite Hz.
        reflexivity.
Qed.

(* ===== encode_shift return witness ===== *)

Lemma proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Proof.
  pre_process.
  Exists out_l0.
  assert (Hi : i = len) by lia.
  rewrite Hi in *.
  clear Hi.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l0 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H10 k Hk).
      rewrite H10.
      assert (Hrange : 97 <= Znth k l 0 <= 122).
      { unfold problem_50_pre in H6. unfold lower_char in H6.
        apply H6. lia. }
      unfold encode_shift_char.
      assert (Hnonneg : 0 <= Znth k l 0 + 5 - 97) by lia.
      assert (H26pos : 0 < 26) by lia.
      pose proof (Z.rem_bound_pos (Znth k l 0 + 5 - 97) 26 Hnonneg H26pos) as [Hrem1 Hrem2].
      lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      unfold problem_50_encode_spec, problem_50_spec.
      rewrite H9. rewrite H5. split.
      * lia.
      * intros k Hk. apply H10. lia.
Qed.

(* ===== p050_decode_shift safety witnesses ===== *)

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hrange : 97 <= Znth i l 0 <= 122).
  { unfold problem_50_pre in H5. unfold lower_char in H5.
    apply H5. lia. }
  assert (Hz : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Hnonneg : 0 <= Znth i (l ++ 0 :: nil) 0 + 21 - 97).
  { rewrite Hz. lia. }
  assert (H26pos : 0 < 26) by lia.
  pose proof (Z.rem_bound_pos (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 Hnonneg H26pos) as [Hrem1 Hrem2].
  apply _derivable1_andp_intros.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hrange : 97 <= Znth i l 0 <= 122).
  { unfold problem_50_pre in H5. unfold lower_char in H5.
    apply H5. lia. }
  assert (Hz : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  apply _derivable1_andp_intros.
  - dump_pre_spatial. rewrite Hz. lia.
  - dump_pre_spatial. rewrite Hz. lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hrange : 97 <= Znth i l 0 <= 122).
  { unfold problem_50_pre in H5. unfold lower_char in H5.
    apply H5. lia. }
  assert (Hz : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  apply _derivable1_andp_intros.
  - dump_pre_spatial. rewrite Hz. lia.
  - dump_pre_spatial. rewrite Hz. lia.
Qed.

(* ===== p050_decode_shift entail witnesses ===== *)

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. intros k Hk. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists (app out_l0_2 (cons (signed_last_nbits ((Znth i (app l (cons 0 nil)) 0 + 21 - 97) % 26 + 97) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1)
      (app out_l0_2 (cons (signed_last_nbits ((Znth i (app l (cons 0 nil)) 0 + 21 - 97) % 26 + 97) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H9. lia.
    + dump_pre_spatial. intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H10. lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H9.
        rewrite Z.sub_diag.
        rewrite Znth0_cons.
        assert (Hrange : 97 <= Znth i l 0 <= 122).
        { unfold problem_50_pre in H6. unfold lower_char in H6.
          apply H6. lia. }
        assert (Hz : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
        { rewrite app_Znth1 by lia. reflexivity. }
        assert (Hnonneg : 0 <= Znth i (app l (cons 0 nil)) 0 + 21 - 97).
        { rewrite Hz. lia. }
        assert (H26pos : 0 < 26) by lia.
        pose proof (Z.rem_bound_pos (Znth i (app l (cons 0 nil)) 0 + 21 - 97) 26 Hnonneg H26pos) as [Hrem1 Hrem2].
        rewrite (signed_last_nbits_eq _ 8 ltac:(lia)).
        2: { lia. }
        unfold decode_shift_char.
        rewrite Hz.
        reflexivity.
Qed.

(* ===== p050_decode_shift return witness ===== *)

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof.
  pre_process.
  Exists out_l0.
  assert (Hi : i = len) by lia.
  rewrite Hi in *.
  clear Hi.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l0 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H10 k Hk).
      rewrite H10.
      assert (Hrange : 97 <= Znth k l 0 <= 122).
      { unfold problem_50_pre in H6. unfold lower_char in H6.
        apply H6. lia. }
      unfold decode_shift_char.
      assert (Hnonneg : 0 <= Znth k l 0 + 21 - 97) by lia.
      assert (H26pos : 0 < 26) by lia.
      pose proof (Z.rem_bound_pos (Znth k l 0 + 21 - 97) 26 Hnonneg H26pos) as [Hrem1 Hrem2].
      lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      unfold problem_50_decode_spec, problem_50_spec.
      rewrite H9. rewrite H5. split.
      * lia.
      * intros k Hk. apply H10. lia.
Qed.
