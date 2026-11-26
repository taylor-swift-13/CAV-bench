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
From SimpleC.EE.CAV.verify_20260614_09491129483_p050_decode_shift Require Import p050_decode_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p050_decode_shift.
Local Open Scope sac.

Lemma proof_of_encode_shift_safety_wit_4 : encode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hc : Znth i (string_lib.c_string l) 0 = Znth i l 0).
  { unfold string_lib.c_string. rewrite app_Znth1; lia. }
  assert (Hlower : 97 <= Znth i l 0 <= 122).
  { apply H3. lia. }
  rewrite Hc.
  pose proof (Z.rem_bound_pos (Znth i l 0 + 5 - 97) 26) as Hmod.
  specialize (Hmod ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hc : Znth i (string_lib.c_string l) 0 = Znth i l 0).
  { unfold string_lib.c_string. rewrite app_Znth1; lia. }
  assert (Hlower : 97 <= Znth i l 0 <= 122).
  { apply H3. lia. }
  rewrite Hc.
  entailer!.
Qed.

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hc : Znth i (string_lib.c_string l) 0 = Znth i l 0).
  { unfold string_lib.c_string. rewrite app_Znth1; lia. }
  assert (Hlower : 97 <= Znth i l 0 <= 122).
  { apply H3. lia. }
  rewrite Hc.
  entailer!.
Qed.

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists nil.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - unfold string_lib.store_string, string_lib.string_length, string_lib.c_string.
    rewrite H5.
    cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &( "n" ) )) # Int  |-> len).
  - split_pures.
    all: dump_pre_spatial;
      try assumption;
      try lia;
      try reflexivity.
    + unfold problem_50_pre.
      intros i Hi.
      rewrite Zlength_nil in Hi.
      lia.
    + unfold problem_50_encode_spec.
      rewrite Zsublist_nil by lia.
      split; [reflexivity | intros k Hk; rewrite Zlength_nil in Hk; lia].
Qed.

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof.
  pre_process.
  assert (Hc : Znth i (string_lib.c_string l) 0 = Znth i l 0).
  { unfold string_lib.c_string. rewrite app_Znth1; lia. }
  assert (Hlower : 97 <= Znth i l 0 <= 122).
  { apply H4. lia. }
  set (e := (((Znth i (string_lib.c_string l) 0 + 5 - 97) % 26) + 97)).
  assert (He_range : 97 <= e < 123).
  { unfold e. rewrite Hc.
    pose proof (Z.rem_bound_pos (Znth i l 0 + 5 - 97) 26) as Hr.
    specialize (Hr ltac:(lia) ltac:(lia)).
    lia.
  }
  assert (He_signed : signed_last_nbits e 8 = e).
  { apply IntLib.signed_last_nbits_eq; lia. }
  Exists ((out_l_2 ++ signed_last_nbits e 8 :: nil)%list).
  split_pure_spatial.
  - unfold string_lib.store_string, string_lib.c_string, string_lib.string_length.
    rewrite H3.
    entailer!.
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia; try reflexivity.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H8.
      lia.
    + unfold problem_50_pre in *.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      { rewrite app_Znth1 by (rewrite H8; lia).
        apply H9. lia. }
      { assert (Hlen_app : Zlength (out_l_2 ++ signed_last_nbits e 8 :: nil) = i + 1).
        { rewrite Zlength_app, Zlength_cons, Zlength_nil, H8. lia. }
        assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by (rewrite H8; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth0_cons. rewrite He_signed.
        unfold lower_char. lia. }
    + unfold problem_50_encode_spec in *.
      destruct H10 as [H10len H10spec].
      split.
      { rewrite Zlength_app, Zlength_cons, Zlength_nil.
        rewrite H8.
        rewrite Zlength_sublist0 by lia.
        lia. }
      { intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        { rewrite app_Znth1 by (rewrite H8; lia).
          rewrite Znth_sublist0 by lia.
          specialize (H10spec k).
          assert (Hsub : 0 <= k < Zlength (sublist 0 i l)).
          { rewrite Zlength_sublist0 by lia. lia. }
          specialize (H10spec Hsub).
          rewrite Znth_sublist0 in H10spec by lia.
          exact H10spec. }
        { assert (Hlen_app : Zlength (out_l_2 ++ signed_last_nbits e 8 :: nil) = i + 1).
          { rewrite Zlength_app, Zlength_cons, Zlength_nil, H8. lia. }
          assert (Hlen_sub : Zlength (sublist 0 (i + 1) l) = i + 1).
          { rewrite Zlength_sublist0 by lia. lia. }
          assert (k = i) by lia.
          subst k.
          rewrite app_Znth2 by (rewrite H8; lia).
          replace (i - Zlength out_l_2) with 0 by lia.
          rewrite Znth0_cons. rewrite He_signed.
          unfold encode_shift_char.
          rewrite Znth_sublist0 by lia.
          unfold e, string_lib.c_string.
          rewrite app_Znth1 by lia.
          reflexivity. } }
Qed.

Lemma proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - unfold string_lib.c_string, string_lib.string_length.
    rewrite H3, <- H11.
    rewrite CharArray.undef_seg_empty.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
    + intros k Hk.
      rewrite <- H3 in Hk.
      pose proof (H4 k Hk).
      unfold lower_char in *.
      lia.
    + intros k Hk.
      rewrite <- H11 in Hk.
      pose proof (H9 k Hk).
      unfold lower_char in *.
      lia.
    + rewrite H11 in H10.
      rewrite <- H3 in H10.
      assert (Hself : sublist 0 (Zlength l) l = l).
      { apply sublist_self. reflexivity. }
      rewrite Hself in H10.
      exact H10.
Qed.

Lemma proof_of_encode_shift_partial_solve_wit_1_aux : encode_shift_partial_solve_wit_1_aux.
Proof. pre_process_default. Qed.

Lemma proof_of_encode_shift_partial_solve_wit_2_aux : encode_shift_partial_solve_wit_2_aux.
Proof. pre_process_default. Qed.

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hc : Znth i (string_lib.c_string l) 0 = Znth i l 0).
  { unfold string_lib.c_string. rewrite app_Znth1; lia. }
  assert (Hlower : 97 <= Znth i l 0 <= 122).
  { apply H3. lia. }
  rewrite Hc.
  pose proof (Z.rem_bound_pos (Znth i l 0 + 21 - 97) 26) as Hmod.
  specialize (Hmod ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hc : Znth i (string_lib.c_string l) 0 = Znth i l 0).
  { unfold string_lib.c_string. rewrite app_Znth1; lia. }
  assert (Hlower : 97 <= Znth i l 0 <= 122).
  { apply H3. lia. }
  rewrite Hc.
  entailer!.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hc : Znth i (string_lib.c_string l) 0 = Znth i l 0).
  { unfold string_lib.c_string. rewrite app_Znth1; lia. }
  assert (Hlower : 97 <= Znth i l 0 <= 122).
  { apply H3. lia. }
  rewrite Hc.
  entailer!.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists nil.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - unfold string_lib.store_string, string_lib.string_length, string_lib.c_string.
    rewrite H5.
    cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &( "n" ) )) # Int  |-> len).
  - split_pures.
    all: dump_pre_spatial;
      try assumption;
      try lia;
      try reflexivity.
    + unfold problem_50_pre.
      intros i Hi.
      rewrite Zlength_nil in Hi.
      lia.
    + unfold problem_50_decode_spec, problem_50_spec.
      rewrite Zsublist_nil by lia.
      split; [reflexivity | intros k Hk; rewrite Zlength_nil in Hk; lia].
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process.
  assert (Hc : Znth i (string_lib.c_string l) 0 = Znth i l 0).
  { unfold string_lib.c_string. rewrite app_Znth1; lia. }
  assert (Hlower : 97 <= Znth i l 0 <= 122).
  { apply H4. lia. }
  set (e := (((Znth i (string_lib.c_string l) 0 + 21 - 97) % 26) + 97)).
  assert (He_range : 97 <= e < 123).
  { unfold e. rewrite Hc.
    pose proof (Z.rem_bound_pos (Znth i l 0 + 21 - 97) 26) as Hr.
    specialize (Hr ltac:(lia) ltac:(lia)).
    lia.
  }
  assert (He_signed : signed_last_nbits e 8 = e).
  { apply IntLib.signed_last_nbits_eq; lia. }
  Exists ((out_l_2 ++ signed_last_nbits e 8 :: nil)%list).
  split_pure_spatial.
  - unfold string_lib.store_string, string_lib.c_string, string_lib.string_length.
    rewrite H3.
    entailer!.
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia; try reflexivity.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H8.
      lia.
    + unfold problem_50_pre in *.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      { rewrite app_Znth1 by (rewrite H8; lia).
        apply H9. lia. }
      { assert (Hlen_app : Zlength (out_l_2 ++ signed_last_nbits e 8 :: nil) = i + 1).
        { rewrite Zlength_app, Zlength_cons, Zlength_nil, H8. lia. }
        assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by (rewrite H8; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth0_cons. rewrite He_signed.
        unfold lower_char. lia. }
    + unfold problem_50_decode_spec, problem_50_spec in *.
      destruct H10 as [H10len H10spec].
      split.
      { rewrite Zlength_app, Zlength_cons, Zlength_nil.
        rewrite H8.
        rewrite Zlength_sublist0 by lia.
        lia. }
      { intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        { rewrite app_Znth1 by (rewrite H8; lia).
          rewrite Znth_sublist0 by lia.
          specialize (H10spec k).
          assert (Hsub : 0 <= k < Zlength (sublist 0 i l)).
          { rewrite Zlength_sublist0 by lia. lia. }
          specialize (H10spec Hsub).
          rewrite Znth_sublist0 in H10spec by lia.
          exact H10spec. }
        { assert (Hlen_app : Zlength (out_l_2 ++ signed_last_nbits e 8 :: nil) = i + 1).
          { rewrite Zlength_app, Zlength_cons, Zlength_nil, H8. lia. }
          assert (Hlen_sub : Zlength (sublist 0 (i + 1) l) = i + 1).
          { rewrite Zlength_sublist0 by lia. lia. }
          assert (k = i) by lia.
          subst k.
          rewrite app_Znth2 by (rewrite H8; lia).
          replace (i - Zlength out_l_2) with 0 by lia.
          rewrite Znth0_cons. rewrite He_signed.
          unfold decode_shift_char.
          rewrite Znth_sublist0 by lia.
          unfold e, string_lib.c_string.
          rewrite app_Znth1 by lia.
          reflexivity. } }
Qed.

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - unfold string_lib.c_string, string_lib.string_length.
    rewrite H3, <- H11.
    rewrite CharArray.undef_seg_empty.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
    + intros k Hk.
      rewrite <- H3 in Hk.
      pose proof (H4 k Hk).
      unfold lower_char in *.
      lia.
    + intros k Hk.
      rewrite <- H11 in Hk.
      pose proof (H9 k Hk).
      unfold lower_char in *.
      lia.
    + rewrite H11 in H10.
      rewrite <- H3 in H10.
      assert (Hself : sublist 0 (Zlength l) l = l).
      { apply sublist_self. reflexivity. }
      rewrite Hself in H10.
      exact H10.
Qed.

Lemma proof_of_p050_decode_shift_partial_solve_wit_1_aux : p050_decode_shift_partial_solve_wit_1_aux.
Proof. pre_process_default. Qed.

Lemma proof_of_p050_decode_shift_partial_solve_wit_2_aux : p050_decode_shift_partial_solve_wit_2_aux.
Proof. pre_process_default. Qed.
