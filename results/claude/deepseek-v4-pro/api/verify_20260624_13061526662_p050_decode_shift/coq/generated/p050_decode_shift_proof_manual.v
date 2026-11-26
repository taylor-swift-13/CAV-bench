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
From SimpleC.EE.CAV.verify_20260624_13061526662_p050_decode_shift Require Import p050_decode_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p050_decode_shift.
Local Open Scope sac.

(* ----- encode_shift manual proofs ----- *)

Lemma proof_of_encode_shift_safety_wit_4 : encode_shift_safety_wit_4.
Proof. pre_process_default. split; dump_pre_spatial; lia. Qed.

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof. pre_process_default. split; dump_pre_spatial; lia. Qed.

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof. pre_process_default. split; dump_pre_spatial; lia. Qed.

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process_default.
  Exists ([] : list Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (retval_2 + 1)).
  cancel.
  - cancel.
  - split; dump_pre_spatial; lia.
  - split; dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; reflexivity.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof.
  pre_process_default.
  Exists (app out_prefix_2 (cons (encode_shift_char (Znth i l 0)) nil)).
  sep_apply_l_atomic (CharArray.full_split_to_missing_i out i (len + 1) (app out_prefix_2 (cons (signed_last_nbits ((((((Znth i (app l (cons 0 nil))) 0) + 5) - 97) mod 26) + 97) 8) nil)) 0).
  { dump_pre_spatial; lia. }
  cancel (CharArray.missing_i out i 0 (len + 1) (app out_prefix_2 (cons (signed_last_nbits ((((((Znth i (app l (cons 0 nil))) 0) + 5) - 97) mod 26) + 97) 8) nil))).
  { Intros_r v. apply_sepcon_adjoint. Intros_p H1. subst v. cancel. }
  split; dump_pre_spatial; lia.
  split; dump_pre_spatial; lia.
  split; dump_pre_spatial; lia.
  split.
  { dump_pre_spatial. rewrite Zlength_app. rewrite Zlength_cons, Zlength_nil.
    match goal with H : Zlength out_prefix_2 = i |- _ => rewrite H; lia end. }
  { dump_pre_spatial. intro k. split; intro Hk.
    - intro. destruct (Z.lt_or_eq k i) as [Hlt | Heq]; [| subst; rewrite Znth_app_1; reflexivity].
      + rewrite Znth_app_1; [| lia].
        match goal with H : forall k, 0 <= k < i -> Znth k out_prefix_2 0 = encode_shift_char (Znth k l 0) |- _ =>
          rewrite H; [reflexivity | lia] end.
      + elim Hk. lia.
    - intro. lia. }
  cancel.
  cancel.
Qed.

Lemma proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Proof.
  pre_process_default.
  Exists out_prefix.
  sep_apply_l_atomic (CharArray.undef_seg_merge_to_empty out (len + 1) (len + 1)).
  { dump_pre_spatial; lia. }
  cancel.
  split; dump_pre_spatial; [| | |].
  - intros k Hk. match goal with H : forall k, 0 <= k < i -> Znth k out_prefix 0 = encode_shift_char (Znth k l 0) |- _ => apply H; lia end.
  - intros k Hk. match goal with H : forall k, 0 <= k < i -> Znth k out_prefix 0 = encode_shift_char (Znth k l 0) |- _ => apply H; lia end.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    match goal with H : Zlength out_prefix = i, H2 : i >= len, H3 : i <= len |- _ => rewrite H; lia end.
  - split.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      match goal with H : Zlength out_prefix = i, H2 : i >= len, H3 : i <= len |- _ => rewrite H; lia end.
    + intros k Hk.
      match goal with H : forall k, 0 <= k < i -> Znth k out_prefix 0 = encode_shift_char (Znth k l 0) |- _ => apply H; lia end.
Qed.

(* ----- p050_decode_shift manual proofs ----- *)

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof. pre_process_default. split; dump_pre_spatial; lia. Qed.

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof. pre_process_default. split; dump_pre_spatial; lia. Qed.

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof. pre_process_default. split; dump_pre_spatial; lia. Qed.

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process_default.
  Exists ([] : list Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (retval_2 + 1)).
  cancel.
  - cancel.
  - split; dump_pre_spatial; lia.
  - split; dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; reflexivity.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process_default.
  Exists (app out_prefix_2 (cons (decode_shift_char (Znth i l 0)) nil)).
  sep_apply_l_atomic (CharArray.full_split_to_missing_i out i (len + 1) (app out_prefix_2 (cons (signed_last_nbits ((((((Znth i (app l (cons 0 nil))) 0) + 21) - 97) mod 26) + 97) 8) nil)) 0).
  { dump_pre_spatial; lia. }
  cancel (CharArray.missing_i out i 0 (len + 1) (app out_prefix_2 (cons (signed_last_nbits ((((((Znth i (app l (cons 0 nil))) 0) + 21) - 97) mod 26) + 97) 8) nil))).
  { Intros_r v. apply_sepcon_adjoint. Intros_p H1. subst v. cancel. }
  split; dump_pre_spatial; lia.
  split; dump_pre_spatial; lia.
  split; dump_pre_spatial; lia.
  split.
  { dump_pre_spatial. rewrite Zlength_app. rewrite Zlength_cons, Zlength_nil.
    match goal with H : Zlength out_prefix_2 = i |- _ => rewrite H; lia end. }
  { dump_pre_spatial. intro k. split; intro Hk.
    - intro. destruct (Z.lt_or_eq k i) as [Hlt | Heq]; [| subst; rewrite Znth_app_1; reflexivity].
      + rewrite Znth_app_1; [| lia].
        match goal with H : forall k, 0 <= k < i -> Znth k out_prefix_2 0 = decode_shift_char (Znth k l 0) |- _ =>
          rewrite H; [reflexivity | lia] end.
      + elim Hk. lia.
    - intro. lia. }
  cancel.
  cancel.
Qed.

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof.
  pre_process_default.
  Exists out_prefix.
  sep_apply_l_atomic (CharArray.undef_seg_merge_to_empty out (len + 1) (len + 1)).
  { dump_pre_spatial; lia. }
  cancel.
  split; dump_pre_spatial; [| | |].
  - intros k Hk. match goal with H : forall k, 0 <= k < i -> Znth k out_prefix 0 = decode_shift_char (Znth k l 0) |- _ => apply H; lia end.
  - intros k Hk. match goal with H : forall k, 0 <= k < i -> Znth k out_prefix 0 = decode_shift_char (Znth k l 0) |- _ => apply H; lia end.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    match goal with H : Zlength out_prefix = i, H2 : i >= len, H3 : i <= len |- _ => rewrite H; lia end.
  - split.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      match goal with H : Zlength out_prefix = i, H2 : i >= len, H3 : i <= len |- _ => rewrite H; lia end.
    + intros k Hk.
      match goal with H : forall k, 0 <= k < i -> Znth k out_prefix 0 = decode_shift_char (Znth k l 0) |- _ => apply H; lia end.
Qed.
