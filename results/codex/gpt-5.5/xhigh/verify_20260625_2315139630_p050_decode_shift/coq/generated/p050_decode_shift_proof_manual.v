Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260625_2315139630_p050_decode_shift Require Import p050_decode_shift_goal.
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
  split_pures; dump_pre_spatial; rewrite app_Znth1 by lia;
    unfold problem_50_pre, lower_char in H5;
    specialize (H5 i ltac:(lia));
    pose proof (Z.rem_bound_pos (Znth i l 0 + 5 - 97) 26 ltac:(lia) ltac:(lia));
    lia.
Qed. 

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; rewrite app_Znth1 by lia;
    unfold problem_50_pre, lower_char in H5;
    specialize (H5 i ltac:(lia)); lia.
Qed. 

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; rewrite app_Znth1 by lia;
    unfold problem_50_pre, lower_char in H5;
    specialize (H5 i ltac:(lia)); lia.
Qed. 

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed. 

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof.
  pre_process.
  assert (Hcur : lower_char (Znth i l 0)).
  { unfold problem_50_pre in H6. apply H6. lia. }
  replace (signed_last_nbits (((Znth i (app l (cons 0 nil)) 0 + 5 - 97) % 26) + 97) 8)
    with (encode_shift_char (Znth i l 0)).
  2: {
    rewrite app_Znth1 by lia.
    unfold encode_shift_char.
    rewrite signed_last_nbits_eq by
      (unfold lower_char in Hcur;
       pose proof (Z.rem_bound_pos (Znth i l 0 + 5 - 97) 26 ltac:(lia) ltac:(lia));
       lia).
    reflexivity.
  }
  Exists (app out_l_2 (cons (encode_shift_char (Znth i l 0)) nil)).
  split_pure_spatial.
  cancel.
  split_pures; dump_pre_spatial; auto; try lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + rewrite app_Znth1 by (rewrite H9; lia).
      apply H10. lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H9; lia).
      rewrite H9. replace (i - i) with 0 by lia.
      rewrite Znth0_cons. reflexivity.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + rewrite app_Znth1 by (rewrite H9; lia).
      apply H11. lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H9; lia).
      rewrite H9. replace (i - i) with 0 by lia.
      rewrite Znth0_cons.
      unfold encode_shift_char.
      unfold lower_char in Hcur.
      pose proof (Z.rem_bound_pos (Znth i l 0 + 5 - 97) 26 ltac:(lia) ltac:(lia)).
      lia.
Qed. 

Lemma proof_of_encode_shift_entail_wit_3 : encode_shift_entail_wit_3.
Proof.
  pre_process.
  assert (i = len) by lia. subst i.
  Exists out_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold problem_50_encode_spec. split; [assumption |].
    intros k Hk. apply H9. lia.
Qed. 

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; rewrite app_Znth1 by lia;
    unfold problem_50_pre, lower_char in H5;
    specialize (H5 i ltac:(lia));
    pose proof (Z.rem_bound_pos (Znth i l 0 + 21 - 97) 26 ltac:(lia) ltac:(lia));
    lia.
Qed. 

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; rewrite app_Znth1 by lia;
    unfold problem_50_pre, lower_char in H5;
    specialize (H5 i ltac:(lia)); lia.
Qed. 

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; rewrite app_Znth1 by lia;
    unfold problem_50_pre, lower_char in H5;
    specialize (H5 i ltac:(lia)); lia.
Qed. 

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed. 

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process.
  assert (Hcur : lower_char (Znth i l 0)).
  { unfold problem_50_pre in H6. apply H6. lia. }
  replace (signed_last_nbits (((Znth i (app l (cons 0 nil)) 0 + 21 - 97) % 26) + 97) 8)
    with (decode_shift_char (Znth i l 0)).
  2: {
    rewrite app_Znth1 by lia.
    unfold decode_shift_char.
    rewrite signed_last_nbits_eq by
      (unfold lower_char in Hcur;
       pose proof (Z.rem_bound_pos (Znth i l 0 + 21 - 97) 26 ltac:(lia) ltac:(lia));
       lia).
    reflexivity.
  }
  Exists (app out_l_2 (cons (decode_shift_char (Znth i l 0)) nil)).
  split_pure_spatial.
  cancel.
  split_pures; dump_pre_spatial; auto; try lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + rewrite app_Znth1 by (rewrite H9; lia).
      apply H10. lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H9; lia).
      rewrite H9. replace (i - i) with 0 by lia.
      rewrite Znth0_cons. reflexivity.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + rewrite app_Znth1 by (rewrite H9; lia).
      apply H11. lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H9; lia).
      rewrite H9. replace (i - i) with 0 by lia.
      rewrite Znth0_cons.
      unfold decode_shift_char.
      unfold lower_char in Hcur.
      pose proof (Z.rem_bound_pos (Znth i l 0 + 21 - 97) 26 ltac:(lia) ltac:(lia)).
      lia.
Qed. 

Lemma proof_of_p050_decode_shift_entail_wit_3 : p050_decode_shift_entail_wit_3.
Proof.
  pre_process.
  assert (i = len) by lia. subst i.
  Exists out_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold problem_50_decode_spec, problem_50_spec. split; [assumption |].
    intros k Hk. apply H9. lia.
Qed. 
