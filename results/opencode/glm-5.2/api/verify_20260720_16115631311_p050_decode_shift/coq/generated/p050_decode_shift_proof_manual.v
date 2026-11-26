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
From SimpleC.EE.CAV.verify_20260720_16115631311_p050_decode_shift Require Import p050_decode_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p050_decode_shift.
Local Open Scope sac.

(* ===== encode_shift (shift = 5, encode_shift_char, problem_50_encode_spec) ===== *)

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hc : 97 <= Znth i l 0 <= 122).
  { match goal with H : problem_50_pre ?ll |- _ =>
      unfold problem_50_pre, lower_char in H; specialize (H i); apply H; lia end. }
  assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  split_pures; dump_pre_spatial; rewrite Heq; lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hc : 97 <= Znth i l 0 <= 122).
  { match goal with H : problem_50_pre ?ll |- _ =>
      unfold problem_50_pre, lower_char in H; specialize (H i); apply H; lia end. }
  assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  split_pures; dump_pre_spatial; rewrite Heq; lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_4 : encode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hc : 97 <= Znth i l 0 <= 122).
  { match goal with H : problem_50_pre ?ll |- _ =>
      unfold problem_50_pre, lower_char in H; specialize (H i); apply H; lia end. }
  assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Hrem : 0 <= Z.rem (Znth i l 0 + 5 - 97) 26 < 26).
  { apply Z.rem_bound_pos; lia. }
  split_pures; dump_pre_spatial; rewrite Heq; lia.
Qed.

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (map encode_shift_char l).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  change (sublist 0 0 (map encode_shift_char l)) with (@nil Z).
  rewrite CharArray.full_empty.
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (&("n") # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite Zlength_correct, map_length, <- Zlength_correct. assumption.
    + dump_pre_spatial.
      unfold problem_50_encode_spec.
      refine (conj _ _); [ rewrite Zlength_correct, map_length, <- Zlength_correct; reflexivity
          | intros k Hk;
            assert (Hklen : 0 <= k < Zlength (map encode_shift_char l)) by (rewrite Zlength_correct, map_length, <- Zlength_correct; assumption);
            rewrite (Znth_indep _ _ _ (encode_shift_char 0)) by assumption;
            unfold Znth; rewrite map_nth; f_equal; unfold Znth; reflexivity ].
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hc : 97 <= Znth i l 0 <= 122).
  { match goal with H : problem_50_pre ?ll |- _ =>
      unfold problem_50_pre, lower_char in H; specialize (H i); apply H; lia end. }
  assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Hrem : 0 <= Z.rem (Znth i l 0 + 5 - 97) 26 < 26).
  { apply Z.rem_bound_pos; lia. }
  assert (Helem : signed_last_nbits ((Znth i (app l (cons 0 nil)) 0 + 5 - 97) % 26 + 97) 8
           = Znth i out_l_2 0).
  { rewrite Heq.
    rewrite (signed_last_nbits_eq ((Znth i l 0 + 5 - 97) % 26 + 97) 8) by lia.
    unfold encode_shift_char. symmetry.
    unfold problem_50_encode_spec in H10; destruct H10 as [_ Hspec].
    specialize (Hspec i). unfold encode_shift_char in Hspec.
    apply Hspec; lia. }
  rewrite Helem.
  replace (sublist 0 (i + 1) out_l_2)
    with (app (sublist 0 i out_l_2) (cons (Znth i out_l_2 0) nil)).
  2: { rewrite (sublist_split 0 (i + 1) i out_l_2) by lia.
       rewrite (sublist_single 0 i out_l_2) by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app (sublist 0 i out_l_2) (cons (Znth i out_l_2 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hi : i = len) by lia.
  rewrite Hi.
  rewrite (sublist_self out_l_2 len) by lia.
  rewrite CharArray.undef_seg_empty.
  (* emp handled by cancel *)
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hc : forall j, 0 <= j < len -> 97 <= Znth j l 0 <= 122).
      { intros j Hj. match goal with H : problem_50_pre ?ll |- _ =>
          unfold problem_50_pre, lower_char in H; apply (H j); lia end. }
      assert (Hspec : forall j, 0 <= j < len -> Znth j out_l_2 0 = encode_shift_char (Znth j l 0)).
      { intros j Hj. match goal with H : problem_50_encode_spec ?ll ?ol |- _ =>
          unfold problem_50_encode_spec in H; destruct H as [_ Hf]; apply (Hf j); lia end. }
      intros k Hk.
      assert (Hrem : 0 <= Z.rem (Znth k l 0 + 5 - 97) 26 < 26).
      { apply Z.rem_bound_pos; specialize (Hc k); lia. }
      rewrite (Hspec k Hk). unfold encode_shift_char. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

(* ===== p050_decode_shift (shift = 21, decode_shift_char, problem_50_decode_spec) ===== *)

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hc : 97 <= Znth i l 0 <= 122).
  { match goal with H : problem_50_pre ?ll |- _ =>
      unfold problem_50_pre, lower_char in H; specialize (H i); apply H; lia end. }
  assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  split_pures; dump_pre_spatial; rewrite Heq; lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hc : 97 <= Znth i l 0 <= 122).
  { match goal with H : problem_50_pre ?ll |- _ =>
      unfold problem_50_pre, lower_char in H; specialize (H i); apply H; lia end. }
  assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  split_pures; dump_pre_spatial; rewrite Heq; lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hc : 97 <= Znth i l 0 <= 122).
  { match goal with H : problem_50_pre ?ll |- _ =>
      unfold problem_50_pre, lower_char in H; specialize (H i); apply H; lia end. }
  assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Hrem : 0 <= Z.rem (Znth i l 0 + 21 - 97) 26 < 26).
  { apply Z.rem_bound_pos; lia. }
  split_pures; dump_pre_spatial; rewrite Heq; lia.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (map decode_shift_char l).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  change (sublist 0 0 (map decode_shift_char l)) with (@nil Z).
  rewrite CharArray.full_empty.
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (&("n") # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite Zlength_correct, map_length, <- Zlength_correct. assumption.
    + dump_pre_spatial.
      unfold problem_50_decode_spec, problem_50_spec. refine (conj _ _); [ rewrite Zlength_correct, map_length, <- Zlength_correct; reflexivity
          | intros k Hk;
            assert (Hklen : 0 <= k < Zlength (map decode_shift_char l)) by (rewrite Zlength_correct, map_length, <- Zlength_correct; assumption);
            rewrite (Znth_indep _ _ _ (decode_shift_char 0)) by assumption;
            unfold Znth; rewrite map_nth; f_equal; unfold Znth; reflexivity ].
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hc : 97 <= Znth i l 0 <= 122).
  { match goal with H : problem_50_pre ?ll |- _ =>
      unfold problem_50_pre, lower_char in H; specialize (H i); apply H; lia end. }
  assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Hrem : 0 <= Z.rem (Znth i l 0 + 21 - 97) 26 < 26).
  { apply Z.rem_bound_pos; lia. }
  assert (Helem : signed_last_nbits ((Znth i (app l (cons 0 nil)) 0 + 21 - 97) % 26 + 97) 8
           = Znth i out_l_2 0).
  { rewrite Heq.
    rewrite (signed_last_nbits_eq ((Znth i l 0 + 21 - 97) % 26 + 97) 8) by lia.
    unfold decode_shift_char. symmetry.
    unfold problem_50_decode_spec, problem_50_spec in H10; destruct H10 as [_ Hspec].
    specialize (Hspec i). unfold decode_shift_char in Hspec.
    apply Hspec; lia. }
  rewrite Helem.
  replace (sublist 0 (i + 1) out_l_2)
    with (app (sublist 0 i out_l_2) (cons (Znth i out_l_2 0) nil)).
  2: { rewrite (sublist_split 0 (i + 1) i out_l_2) by lia.
       rewrite (sublist_single 0 i out_l_2) by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app (sublist 0 i out_l_2) (cons (Znth i out_l_2 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. first [lia | assumption].
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hi : i = len) by lia.
  rewrite Hi.
  rewrite (sublist_self out_l_2 len) by lia.
  rewrite CharArray.undef_seg_empty.
  (* emp handled by cancel *)
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hc : forall j, 0 <= j < len -> 97 <= Znth j l 0 <= 122).
      { intros j Hj. match goal with H : problem_50_pre ?ll |- _ =>
          unfold problem_50_pre, lower_char in H; apply (H j); lia end. }
      assert (Hspec : forall j, 0 <= j < len -> Znth j out_l_2 0 = decode_shift_char (Znth j l 0)).
      { intros j Hj. match goal with H : problem_50_decode_spec ?ll ?ol |- _ =>
          unfold problem_50_decode_spec, problem_50_spec in H; destruct H as [_ Hf]; apply (Hf j); lia end. }
      intros k Hk.
      assert (Hrem : 0 <= Z.rem (Znth k l 0 + 21 - 97) 26 < 26).
      { apply Z.rem_bound_pos; specialize (Hc k); lia. }
      rewrite (Hspec k Hk). unfold decode_shift_char. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.
