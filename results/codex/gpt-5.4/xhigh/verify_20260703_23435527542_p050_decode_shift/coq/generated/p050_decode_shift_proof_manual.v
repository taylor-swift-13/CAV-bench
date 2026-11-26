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
From SimpleC.EE.CAV.verify_20260703_23435527542_p050_decode_shift Require Import p050_decode_shift_goal.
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
  split_pures.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    assert (Hrem : 0 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 < 26).
    { apply Z.rem_bound_pos; lia. }
    destruct Hrem as [_ Hrem].
    lia.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    assert (Hrem : 0 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 < 26).
    { apply Z.rem_bound_pos; lia. }
    lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    destruct Hlower as [_ Hupper].
    lia.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    destruct Hlower as [_ Hupper].
    lia.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    lia.
Qed.

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists nil.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel.
  - repeat first
      [ progress split_pures
      | progress dump_pre_spatial
      | lia
      | reflexivity
      | assumption
      | intros; lia ].
Qed.

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists (app out_prefix_2 (cons (signed_last_nbits (Z.rem (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 + 97) 8) nil)).
  split_pure_spatial.
  - cancel.
    cancel.
  - split_pures.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H10.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H9.
        rewrite Z.sub_diag.
        simpl.
        assert (Hrange : 97 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 + 97 < 128).
        { assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
          { rewrite app_Znth1 by lia. apply H1. lia. }
          assert (Hrem : 0 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 < 26).
          { apply Z.rem_bound_pos; lia. }
          lia.
        }
        rewrite signed_last_nbits_eq by lia.
        unfold encode_shift_char.
        rewrite app_Znth1 by lia.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H11.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H9.
        rewrite Z.sub_diag.
        simpl.
        assert (Hrange : 97 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 + 97 < 128).
        { assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
          { rewrite app_Znth1 by lia. apply H1. lia. }
          assert (Hrem : 0 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 < 26).
          { apply Z.rem_bound_pos; lia. }
          lia.
        }
        rewrite signed_last_nbits_eq by lia.
        change
          (Znth 0
             ((Z.rem (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 + 97) :: nil) 0)
          with (Z.rem (Znth i (l ++ 0 :: nil) 0 + 5 - 97) 26 + 97).
        lia.
Qed.

Lemma proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  assert (HZ : Zlength out_prefix = len) by lia.
  Exists out_prefix.
  rewrite HZ.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial.
      intros k Hk.
      apply H11.
      lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      unfold problem_50_encode_spec.
      split.
      * rewrite HZ, H3.
        reflexivity.
      * intros k Hk.
        apply H10.
        lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    assert (Hrem : 0 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 < 26).
    { apply Z.rem_bound_pos; lia. }
    destruct Hrem as [_ Hrem].
    lia.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    assert (Hrem : 0 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 < 26).
    { apply Z.rem_bound_pos; lia. }
    lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    destruct Hlower as [_ Hupper].
    lia.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    destruct Hlower as [_ Hupper].
    lia.
  - dump_pre_spatial.
    assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
    { rewrite app_Znth1 by lia. apply H0. lia. }
    lia.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists nil.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel.
  - repeat first
      [ progress split_pures
      | progress dump_pre_spatial
      | lia
      | reflexivity
      | assumption
      | intros; lia ].
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists (app out_prefix_2 (cons (signed_last_nbits (Z.rem (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 + 97) 8) nil)).
  split_pure_spatial.
  - cancel.
    cancel.
  - split_pures.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H10.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H9.
        rewrite Z.sub_diag.
        simpl.
        assert (Hrange : 97 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 + 97 < 128).
        { assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
          { rewrite app_Znth1 by lia. apply H1. lia. }
          assert (Hrem : 0 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 < 26).
          { apply Z.rem_bound_pos; lia. }
          lia.
        }
        rewrite signed_last_nbits_eq by lia.
        unfold decode_shift_char.
        rewrite app_Znth1 by lia.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H11.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H9.
        rewrite Z.sub_diag.
        simpl.
        assert (Hrange : 97 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 + 97 < 128).
        { assert (Hlower : 97 <= Znth i (l ++ 0 :: nil) 0 <= 122).
          { rewrite app_Znth1 by lia. apply H1. lia. }
          assert (Hrem : 0 <= Z.rem (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 < 26).
          { apply Z.rem_bound_pos; lia. }
          lia.
        }
        rewrite signed_last_nbits_eq by lia.
        change
          (Znth 0
             ((Z.rem (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 + 97) :: nil) 0)
          with (Z.rem (Znth i (l ++ 0 :: nil) 0 + 21 - 97) 26 + 97).
        lia.
Qed.

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  assert (HZ : Zlength out_prefix = len) by lia.
  Exists out_prefix.
  rewrite HZ.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial.
      intros k Hk.
      apply H11.
      lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      unfold problem_50_decode_spec, problem_50_spec.
      split.
      * rewrite HZ, H3.
        reflexivity.
      * intros k Hk.
        apply H10.
        lia.
Qed.
