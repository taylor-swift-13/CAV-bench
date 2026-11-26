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
From SimpleC.EE.CAV.verify_20260619_22450315420_p050_decode_shift Require Import p050_decode_shift_goal.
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
  split_pures; dump_pre_spatial;
    match goal with
    | Hpre: problem_50_pre ?l,
      Hlen: Zlength ?l = ?len |- context[Znth ?i (app ?l (cons 0 nil)) 0] =>
        pose proof (Hpre i ltac:(lia)) as Hlower;
        rewrite app_Znth1 by lia;
        unfold lower_char in Hlower;
        pose proof (Z.rem_bound_pos (Znth i l 0 + 5 - 97) 26 ltac:(lia));
        lia
    end.
Qed.

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    match goal with
    | Hpre: problem_50_pre ?l,
      Hlen: Zlength ?l = ?len |- context[Znth ?i (app ?l (cons 0 nil)) 0] =>
        pose proof (Hpre i ltac:(lia)) as Hlower;
        rewrite app_Znth1 by lia;
        unfold lower_char in Hlower;
        lia
    end.
Qed.

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    match goal with
    | Hpre: problem_50_pre ?l,
      Hlen: Zlength ?l = ?len |- context[Znth ?i (app ?l (cons 0 nil)) 0] =>
        pose proof (Hpre i ltac:(lia)) as Hlower;
        rewrite app_Znth1 by lia;
        unfold lower_char in Hlower;
        lia
    end.
Qed.

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  replace retval_2 with len by lia.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel ((&("n")) # Int |-> len).
    cancel (CharArray.undef_seg retval 0 (len + 1)).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (encode_shift_char (Znth i l 0)) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    replace (encode_shift_char (Znth i l 0))
      with (signed_last_nbits (((Znth i (l ++ 0 :: nil) 0 + 5 - 97) % 26 + 97)) 8).
    + cancel (CharArray.full out (i + 1)
        (out_l_2 ++ signed_last_nbits (((Znth i (l ++ 0 :: nil) 0 + 5 - 97) % 26 + 97)) 8 :: nil)).
    + unfold encode_shift_char.
      pose proof (H5 i ltac:(lia)) as Hlower.
      rewrite app_Znth1 by lia.
      unfold lower_char in Hlower.
      pose proof (Z.rem_bound_pos (Znth i l 0 + 5 - 97) 26 ltac:(lia)) as Hrem.
      rewrite signed_last_nbits_eq; lia.
  - split_pures; dump_pre_spatial; auto; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + intros k_2 Hk_2.
      destruct (Z.eq_dec k_2 i).
      * subst k_2.
        rewrite app_Znth2 by lia.
        rewrite H4, Zminus_diag, Znth0_cons.
        unfold encode_shift_char.
        pose proof (H5 i ltac:(lia)) as Hlower.
        unfold lower_char in Hlower.
        pose proof (Z.rem_bound_pos (Znth i l 0 + 5 - 97) 26 ltac:(lia)) as Hrem.
        reflexivity.
      * rewrite app_Znth1 by lia.
        apply H8; lia.
    + intros k_3 Hk_3.
      destruct (Z.eq_dec k_3 i).
      * subst k_3.
        rewrite app_Znth2 by lia.
        rewrite H4, Zminus_diag, Znth0_cons.
        unfold encode_shift_char.
        pose proof (H5 i ltac:(lia)) as Hlower.
        unfold lower_char in Hlower.
        pose proof (Z.rem_bound_pos (Znth i l 0 + 5 - 97) 26 ltac:(lia)) as Hrem.
        lia.
      * rewrite app_Znth1 by lia.
        apply H9; lia.
Qed.

Lemma proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - replace i with len by lia.
    rewrite (CharArray.undef_seg_empty out (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (len + 1) (out_l_2 ++ 0 :: nil)).
    cancel emp.
  - split_pures; dump_pre_spatial; auto; try lia.
    + intros k Hk.
      replace i with len in * by lia.
      apply H9; lia.
    + replace i with len in * by lia.
      unfold problem_50_encode_spec.
      split.
      * lia.
      * intros k Hk.
        apply H8; lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    match goal with
    | Hpre: problem_50_pre ?l,
      Hlen: Zlength ?l = ?len |- context[Znth ?i (app ?l (cons 0 nil)) 0] =>
        pose proof (Hpre i ltac:(lia)) as Hlower;
        rewrite app_Znth1 by lia;
        unfold lower_char in Hlower;
        pose proof (Z.rem_bound_pos (Znth i l 0 + 21 - 97) 26 ltac:(lia));
        lia
    end.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    match goal with
    | Hpre: problem_50_pre ?l,
      Hlen: Zlength ?l = ?len |- context[Znth ?i (app ?l (cons 0 nil)) 0] =>
        pose proof (Hpre i ltac:(lia)) as Hlower;
        rewrite app_Znth1 by lia;
        unfold lower_char in Hlower;
        lia
    end.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    match goal with
    | Hpre: problem_50_pre ?l,
      Hlen: Zlength ?l = ?len |- context[Znth ?i (app ?l (cons 0 nil)) 0] =>
        pose proof (Hpre i ltac:(lia)) as Hlower;
        rewrite app_Znth1 by lia;
        unfold lower_char in Hlower;
        lia
    end.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  replace retval_2 with len by lia.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel ((&("n")) # Int |-> len).
    cancel (CharArray.undef_seg retval 0 (len + 1)).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (decode_shift_char (Znth i l 0)) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    replace (decode_shift_char (Znth i l 0))
      with (signed_last_nbits (((Znth i (l ++ 0 :: nil) 0 + 21 - 97) % 26 + 97)) 8).
    + entailer!.
    + unfold decode_shift_char.
      pose proof (H5 i ltac:(lia)) as Hlower.
      rewrite app_Znth1 by lia.
      unfold lower_char in Hlower.
      pose proof (Z.rem_bound_pos (Znth i l 0 + 21 - 97) 26 ltac:(lia)) as Hrem.
      rewrite signed_last_nbits_eq; lia.
  - split_pures; dump_pre_spatial; auto; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + intros k_2 Hk_2.
      destruct (Z.eq_dec k_2 i).
      * subst k_2.
        rewrite app_Znth2 by lia.
        rewrite H4, Zminus_diag, Znth0_cons.
        unfold decode_shift_char.
        pose proof (H5 i ltac:(lia)) as Hlower.
        unfold lower_char in Hlower.
        pose proof (Z.rem_bound_pos (Znth i l 0 + 21 - 97) 26 ltac:(lia)) as Hrem.
        reflexivity.
      * rewrite app_Znth1 by lia.
        apply H8; lia.
    + intros k_3 Hk_3.
      destruct (Z.eq_dec k_3 i).
      * subst k_3.
        rewrite app_Znth2 by lia.
        rewrite H4, Zminus_diag, Znth0_cons.
        unfold decode_shift_char.
        pose proof (H5 i ltac:(lia)) as Hlower.
        unfold lower_char in Hlower.
        pose proof (Z.rem_bound_pos (Znth i l 0 + 21 - 97) 26 ltac:(lia)) as Hrem.
        lia.
      * rewrite app_Znth1 by lia.
        apply H9; lia.
Qed.

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - replace i with len by lia.
    rewrite (CharArray.undef_seg_empty out (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (len + 1) (out_l_2 ++ 0 :: nil)).
    cancel emp.
  - split_pures; dump_pre_spatial; auto; try lia.
    + intros k Hk.
      replace i with len in * by lia.
      apply H9; lia.
    + replace i with len in * by lia.
      unfold problem_50_decode_spec, problem_50_spec.
      split.
      * lia.
      * intros k Hk.
        apply H8; lia.
Qed.
