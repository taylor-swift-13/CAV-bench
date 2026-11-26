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
From SimpleC.EE.CAV.verify_20260620_22193524576_p050_decode_shift Require Import p050_decode_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import compcert.lib.Coqlib.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p050_decode_shift.
Local Open Scope sac.

Ltac subst_eqs :=
  repeat match goal with
  | H: ?x = _ |- _ => is_var x; subst x
  end.

Ltac get_ascii_range :=
  match goal with
  | H: ascii_range _ |- _ => apply H; lia
  end.

Ltac get_lower_char :=
  match goal with
  | H: problem_50_pre _ |- _ => apply H; lia
  end.

Ltac get_invariant_eq :=
  match goal with
  | H: forall k : Z, 0 <= k < _ -> Znth k _ 0 = _ (Znth k _ 0) |- _ =>
      apply H; lia
  end.

Lemma proof_of_encode_shift_safety_wit_4 : encode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hz: 0 <= Znth i (app l (0 :: nil)) 0 < 256).
  { rewrite app_Znth1 by lia. get_ascii_range. }
  assert (Hmod: -26 < (Znth i (app l (0 :: nil)) 0 + 5 - 97) % 26 < 26).
  { pose proof (Z.rem_bound_abs (Znth i (app l (0 :: nil)) 0 + 5 - 97) 26 ltac:(lia)) as Habs.
    change (Z.abs 26) with 26 in Habs. apply Z.abs_lt in Habs. exact Habs. }
  entailer!.
  all: lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hz: 0 <= Znth i (app l (0 :: nil)) 0 < 256).
  { rewrite app_Znth1 by lia. get_ascii_range. }
  entailer!.
  all: lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hz: 0 <= Znth i (app l (0 :: nil)) 0 < 256).
  { rewrite app_Znth1 by lia. get_ascii_range. }
  entailer!.
  all: lia.
Qed.

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process.
  subst_eqs.
  sep_apply CharArray.undef_full_to_undef_seg.
  Exists l.
  assert (Hnil: sublist 0 0 l = @nil Z).
  { unfold sublist. simpl. reflexivity. }
  rewrite Hnil.
  rewrite (CharArray.seg_empty retval 0 0).
  entailer!.
Qed.

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof.
  pre_process.
  subst_eqs.
  remember (signed_last_nbits (((((Znth i (app l (0 :: nil)) 0) + 5) - 97) % 26) + 97) 8) as v.
  set (out_l := app (sublist 0 i out_l_2) (cons v (sublist (i + 1) len out_l_2))).
  Exists out_l.
  assert (Hlen_out: Zlength out_l = len).
  { subst out_l. rewrite Zlength_app. rewrite Zlength_cons.
    rewrite (Zlength_sublist0 _ _) by lia. rewrite (Zlength_sublist _ _ _) by lia. lia. }
  assert (Hprefix: sublist 0 (i + 1) out_l = app (sublist 0 i out_l_2) (cons v nil)).
  { subst out_l.
    replace (app (sublist 0 i out_l_2) (cons v (sublist (i + 1) len out_l_2)))
       with (app (app (sublist 0 i out_l_2) (cons v nil)) (sublist (i + 1) len out_l_2)).
    - replace (i + 1) with (Zlength (app (sublist 0 i out_l_2) (cons v nil))) at 1.
      + rewrite (sublist_app_exact1 (app (sublist 0 i out_l_2) (cons v nil)) (sublist (i + 1) len out_l_2));
          reflexivity.
      + rewrite Zlength_app, Zlength_cons, Zlength_nil, Zlength_sublist0 by lia. lia.
    - rewrite <- app_assoc. reflexivity. }
  rewrite Hprefix.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
    cancel (CharArray.seg out 0 (i + 1) (app (sublist 0 i out_l_2) (cons v nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try (intros; try lia; try tauto).
    + apply H9; lia.
    + destruct (Z.eq_dec k_2 i) as [Hki | Hki].
      * subst k_2. subst out_l.
        rewrite (app_Znth2 0 (sublist 0 i out_l_2) (v :: sublist (i + 1) len out_l_2) i)
          by (rewrite (Zlength_sublist0 _ _) by lia; lia).
        rewrite (Zlength_sublist0 _ _) by lia. replace (i - i) with 0 by lia.
        rewrite Znth0_cons. subst v.
        assert (Hc: 97 <= Znth i l 0 <= 122) by get_lower_char.
        assert (Hzi: Znth i (app l (0 :: nil)) 0 = Znth i l 0).
        { rewrite app_Znth1 by lia. reflexivity. }
        rewrite Hzi.
        assert (Hsigned: forall x, 0 <= x < 128 -> signed_last_nbits x 8 = x).
        { intros x Hx. unfold signed_last_nbits.
          assert (Hxmod: x mod 2 ^ 8 = x) by (apply Z.mod_small; lia).
          rewrite Hxmod. destruct (zlt x (2 ^ (8 - 1))); lia. }
        rewrite Hsigned.
        -- unfold encode_shift_char. reflexivity.
        -- assert (0 <= (Znth i l 0 + 5 - 97) % 26 < 26) by (apply Z.rem_bound_pos; lia). lia.
      * subst out_l.
        rewrite (app_Znth1 0 (sublist 0 i out_l_2) (v :: sublist (i + 1) len out_l_2) k_2)
          by (rewrite (Zlength_sublist0 _ _) by lia; lia).
        rewrite Znth_sublist0 by lia.
        get_invariant_eq.
    + destruct (Z.eq_dec k_3 i) as [Hki | Hki].
      * subst k_3. subst out_l.
        rewrite (app_Znth2 0 (sublist 0 i out_l_2) (v :: sublist (i + 1) len out_l_2) i)
          by (rewrite (Zlength_sublist0 _ _) by lia; lia).
        rewrite (Zlength_sublist0 _ _) by lia. replace (i - i) with 0 by lia.
        rewrite Znth0_cons. subst v.
        assert (Hc: 97 <= Znth i l 0 <= 122) by get_lower_char.
        assert (Hzi: Znth i (app l (0 :: nil)) 0 = Znth i l 0).
        { rewrite app_Znth1 by lia. reflexivity. }
        rewrite Hzi.
        assert (Hsigned: forall x, 0 <= x < 128 -> signed_last_nbits x 8 = x).
        { intros x Hx. unfold signed_last_nbits.
          assert (Hxmod: x mod 2 ^ 8 = x) by (apply Z.mod_small; lia).
          rewrite Hxmod. destruct (zlt x (2 ^ (8 - 1))); lia. }
        rewrite Hsigned.
        -- assert (0 <= (Znth i l 0 + 5 - 97) % 26 < 26) by (apply Z.rem_bound_pos; lia). lia.
        -- assert (0 <= (Znth i l 0 + 5 - 97) % 26 < 26) by (apply Z.rem_bound_pos; lia). lia.
      * subst out_l.
        rewrite (app_Znth1 0 (sublist 0 i out_l_2) (v :: sublist (i + 1) len out_l_2) k_3)
          by (rewrite (Zlength_sublist0 _ _) by lia; lia).
        rewrite Znth_sublist0 by lia.
        match goal with
        | H: forall k : Z, 0 <= k < i -> Znth k out_l_2 0 <> 0 |- _ => apply H; lia
        end.
Qed.

Lemma proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Proof.
  pre_process.
  subst_eqs.
  assert (Hi: i = len) by lia. subst i.
  Exists out_l_2.
  assert (Hprefix: sublist 0 len out_l_2 = out_l_2).
  { apply sublist_self. lia. }
  rewrite Hprefix.
  sep_apply_l_atomic (CharArray.seg_to_full out 0 (len + 1) (app out_l_2 (0 :: nil))).
  sep_apply_l_atomic (CharArray.undef_seg_empty out (len + 1)).
  replace (out + 0 * sizeof (CHAR)) with out by lia.
  replace (len + 1 - 0) with (len + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (0 :: nil))).
  - split_pures; dump_pre_spatial; try (intros; try lia; try tauto).
    + apply H9; lia.
    + apply H12; lia.
    + unfold problem_50_encode_spec. split; [lia|].
      intros k Hk. get_invariant_eq.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof.
  pre_process.
  assert (Hz: 0 <= Znth i (app l (0 :: nil)) 0 < 256).
  { rewrite app_Znth1 by lia. get_ascii_range. }
  assert (Hmod: -26 < (Znth i (app l (0 :: nil)) 0 + 21 - 97) % 26 < 26).
  { pose proof (Z.rem_bound_abs (Znth i (app l (0 :: nil)) 0 + 21 - 97) 26 ltac:(lia)) as Habs.
    change (Z.abs 26) with 26 in Habs. apply Z.abs_lt in Habs. exact Habs. }
  entailer!.
  all: lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof.
  pre_process.
  assert (Hz: 0 <= Znth i (app l (0 :: nil)) 0 < 256).
  { rewrite app_Znth1 by lia. get_ascii_range. }
  entailer!.
  all: lia.
Qed.

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof.
  pre_process.
  assert (Hz: 0 <= Znth i (app l (0 :: nil)) 0 < 256).
  { rewrite app_Znth1 by lia. get_ascii_range. }
  entailer!.
  all: lia.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof.
  pre_process.
  subst_eqs.
  sep_apply CharArray.undef_full_to_undef_seg.
  Exists l.
  assert (Hnil: sublist 0 0 l = @nil Z).
  { unfold sublist. simpl. reflexivity. }
  rewrite Hnil.
  rewrite (CharArray.seg_empty retval 0 0).
  entailer!.
Qed.

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof.
  pre_process.
  subst_eqs.
  remember (signed_last_nbits (((((Znth i (app l (0 :: nil)) 0) + 21) - 97) % 26) + 97) 8) as v.
  set (out_l := app (sublist 0 i out_l_2) (cons v (sublist (i + 1) len out_l_2))).
  Exists out_l.
  assert (Hlen_out: Zlength out_l = len).
  { subst out_l. rewrite Zlength_app. rewrite Zlength_cons.
    rewrite (Zlength_sublist0 _ _) by lia. rewrite (Zlength_sublist _ _ _) by lia. lia. }
  assert (Hprefix: sublist 0 (i + 1) out_l = app (sublist 0 i out_l_2) (cons v nil)).
  { subst out_l.
    replace (app (sublist 0 i out_l_2) (cons v (sublist (i + 1) len out_l_2)))
       with (app (app (sublist 0 i out_l_2) (cons v nil)) (sublist (i + 1) len out_l_2)).
    - replace (i + 1) with (Zlength (app (sublist 0 i out_l_2) (cons v nil))) at 1.
      + rewrite (sublist_app_exact1 (app (sublist 0 i out_l_2) (cons v nil)) (sublist (i + 1) len out_l_2));
          reflexivity.
      + rewrite Zlength_app, Zlength_cons, Zlength_nil, Zlength_sublist0 by lia. lia.
    - rewrite <- app_assoc. reflexivity. }
  rewrite Hprefix.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
    cancel (CharArray.seg out 0 (i + 1) (app (sublist 0 i out_l_2) (cons v nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try (intros; try lia; try tauto).
    + apply H9; lia.
    + destruct (Z.eq_dec k_2 i) as [Hki | Hki].
      * subst k_2. subst out_l.
        rewrite (app_Znth2 0 (sublist 0 i out_l_2) (v :: sublist (i + 1) len out_l_2) i)
          by (rewrite (Zlength_sublist0 _ _) by lia; lia).
        rewrite (Zlength_sublist0 _ _) by lia. replace (i - i) with 0 by lia.
        rewrite Znth0_cons. subst v.
        assert (Hc: 97 <= Znth i l 0 <= 122) by get_lower_char.
        assert (Hzi: Znth i (app l (0 :: nil)) 0 = Znth i l 0).
        { rewrite app_Znth1 by lia. reflexivity. }
        rewrite Hzi.
        assert (Hsigned: forall x, 0 <= x < 128 -> signed_last_nbits x 8 = x).
        { intros x Hx. unfold signed_last_nbits.
          assert (Hxmod: x mod 2 ^ 8 = x) by (apply Z.mod_small; lia).
          rewrite Hxmod. destruct (zlt x (2 ^ (8 - 1))); lia. }
        rewrite Hsigned.
        -- unfold decode_shift_char. reflexivity.
        -- assert (0 <= (Znth i l 0 + 21 - 97) % 26 < 26) by (apply Z.rem_bound_pos; lia). lia.
      * subst out_l.
        rewrite (app_Znth1 0 (sublist 0 i out_l_2) (v :: sublist (i + 1) len out_l_2) k_2)
          by (rewrite (Zlength_sublist0 _ _) by lia; lia).
        rewrite Znth_sublist0 by lia.
        get_invariant_eq.
    + destruct (Z.eq_dec k_3 i) as [Hki | Hki].
      * subst k_3. subst out_l.
        rewrite (app_Znth2 0 (sublist 0 i out_l_2) (v :: sublist (i + 1) len out_l_2) i)
          by (rewrite (Zlength_sublist0 _ _) by lia; lia).
        rewrite (Zlength_sublist0 _ _) by lia. replace (i - i) with 0 by lia.
        rewrite Znth0_cons. subst v.
        assert (Hc: 97 <= Znth i l 0 <= 122) by get_lower_char.
        assert (Hzi: Znth i (app l (0 :: nil)) 0 = Znth i l 0).
        { rewrite app_Znth1 by lia. reflexivity. }
        rewrite Hzi.
        assert (Hsigned: forall x, 0 <= x < 128 -> signed_last_nbits x 8 = x).
        { intros x Hx. unfold signed_last_nbits.
          assert (Hxmod: x mod 2 ^ 8 = x) by (apply Z.mod_small; lia).
          rewrite Hxmod. destruct (zlt x (2 ^ (8 - 1))); lia. }
        rewrite Hsigned.
        -- assert (0 <= (Znth i l 0 + 21 - 97) % 26 < 26) by (apply Z.rem_bound_pos; lia). lia.
        -- assert (0 <= (Znth i l 0 + 21 - 97) % 26 < 26) by (apply Z.rem_bound_pos; lia). lia.
      * subst out_l.
        rewrite (app_Znth1 0 (sublist 0 i out_l_2) (v :: sublist (i + 1) len out_l_2) k_3)
          by (rewrite (Zlength_sublist0 _ _) by lia; lia).
        rewrite Znth_sublist0 by lia.
        match goal with
        | H: forall k : Z, 0 <= k < i -> Znth k out_l_2 0 <> 0 |- _ => apply H; lia
        end.
Qed.

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof.
  pre_process.
  subst_eqs.
  assert (Hi: i = len) by lia. subst i.
  Exists out_l_2.
  assert (Hprefix: sublist 0 len out_l_2 = out_l_2).
  { apply sublist_self. lia. }
  rewrite Hprefix.
  sep_apply_l_atomic (CharArray.seg_to_full out 0 (len + 1) (app out_l_2 (0 :: nil))).
  sep_apply_l_atomic (CharArray.undef_seg_empty out (len + 1)).
  replace (out + 0 * sizeof (CHAR)) with out by lia.
  replace (len + 1 - 0) with (len + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (0 :: nil))).
  - split_pures; dump_pre_spatial; try (intros; try lia; try tauto).
    + apply H9; lia.
    + apply H12; lia.
    + unfold problem_50_decode_spec. split; [lia|].
      intros k Hk. get_invariant_eq.
Qed.

