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
From SimpleC.EE.CAV.verify_20260611_191358v_p050_decode_shift Require Import p050_decode_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  - match goal with
    | Hlen : Zlength l = len |- _ => rewrite Hlen
    end.
    cancel.
  - intros k Hk.
    match goal with
    | Hlen : Zlength l = len,
      Hrange : forall k_2 : Z, 0 <= k_2 < len -> _ |- _ =>
        rewrite Hlen in Hk;
        specialize (Hrange k Hk)
    end.
    lia.
  - intros k Hk.
    match goal with
    | Hlen : Zlength l = len,
      Hrange : forall k_2 : Z, 0 <= k_2 < len -> _ |- _ =>
        rewrite Hlen in Hk;
        specialize (Hrange k Hk)
    end.
    lia.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (retval_2 + 1)).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - subst retval_2.
    subst len.
    cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | Hrange : forall k_2 : Z, 0 <= k_2 < Zlength l -> _ |- _ =>
          specialize (Hrange k)
      end.
      lia.
    + reflexivity.
    + intros k Hk. lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof.
  pre_process.
  Intros wv.
  entailer!.
  - assert (Habs :
        Z.abs (Z.rem (Znth i (app l (cons 0 nil)) 0 + 21 - 97) 26) < Z.abs 26).
    { apply Z.rem_bound_abs. lia. }
    apply Z.abs_lt in Habs.
    lia.
  - assert (Habs :
        Z.abs (Z.rem (Znth i (app l (cons 0 nil)) 0 + 21 - 97) 26) < Z.abs 26).
    { apply Z.rem_bound_abs. lia. }
    apply Z.abs_lt in Habs.
    lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i s_pre i (n + 1) (app l (cons 0 nil)) 0).
  - dump_pre_spatial. lia.
  - prop_apply (valid_store_char (s_pre + i * sizeof (CHAR))).
    Intros.
    match goal with
    | Htmp : (_ <= Znth i (app l (cons 0 nil) ) 0 <= _) /\ _ |- _ =>
        destruct Htmp as [Hrange _]
    end.
    entailer!.
    + change Byte.min_signed with (-128) in Hrange.
      change Byte.max_signed with 127 in Hrange.
      destruct Hrange as [Hmin Hmax].
      lia.
    + change Byte.min_signed with (-128) in Hrange.
      change Byte.max_signed with 127 in Hrange.
      destruct Hrange as [Hmin Hmax].
      lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i s_pre i (n + 1) (app l (cons 0 nil)) 0).
  - dump_pre_spatial. lia.
  - prop_apply (valid_store_char (s_pre + i * sizeof (CHAR))).
    Intros.
    match goal with
    | Htmp : (_ <= Znth i (app l (cons 0 nil) ) 0 <= _) /\ _ |- _ =>
        destruct Htmp as [Hrange _]
    end.
    entailer!.
    + change Byte.min_signed with (-128) in Hrange.
      change Byte.max_signed with 127 in Hrange.
      destruct Hrange as [Hmin Hmax].
      lia.
    + change Byte.min_signed with (-128) in Hrange.
      change Byte.max_signed with 127 in Hrange.
      destruct Hrange as [Hmin Hmax].
      lia.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_3 : p050_decode_shift_entail_wit_3.
Proof.
  pre_process.
  assert (Hi_lt_len : i < Zlength l) by lia.
  assert (Hrange_i :
      97 <= ((((Znth i l 0) + 21) - 97) mod 26) + 97 /\
      ((((Znth i l 0) + 21) - 97) mod 26) + 97 <= 122).
  {
    assert (Habs :
        Z.abs (Z.rem (Znth i l 0 + 21 - 97) 26) < Z.abs 26).
    { apply Z.rem_bound_abs. lia. }
    apply Z.abs_lt in Habs.
    lia.
  }
  rewrite app_Znth1 in * by lia.
  rewrite signed_last_nbits_eq by lia.
  Exists (out0_2 ++ (((((Znth i l 0) + 21) - 97) mod 26) + 97) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1)
      (out0_2 ++ (((((Znth i l 0) + 21) - 97) mod 26) + 97) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app.
      simpl.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * rewrite app_Znth2 by (rewrite Zlength_app; simpl; lia).
        rewrite Zlength_app; simpl.
        replace (i - Zlength out0_2) with 0 by lia.
        simpl.
        destruct Hrange_i as [Hlo Hhi].
        repeat split; lia.
      * rewrite app_Znth1 by lia.
        match goal with
        | Hforall :
            forall k_2 : Z,
              0 <= k_2 < i ->
              (((Znth k_2 out0_2 0 =
                 (((((Znth k_2 l 0) + 21) - 97) mod 26) + 97) /\
                 97 <= Znth k_2 out0_2 0) /\
                Znth k_2 out0_2 0 <= 122)) |- _ =>
            specialize (Hforall k)
        end.
        lia.
Qed.

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out0.
  rewrite (CharArray.undef_seg_empty out_2 len).
  split_pure_spatial.
  - cancel (CharArray.full out_2 (len + 1) (app out0 (cons 0 nil))).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
Qed.
