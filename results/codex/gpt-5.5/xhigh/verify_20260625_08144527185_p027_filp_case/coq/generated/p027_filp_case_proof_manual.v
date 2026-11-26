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
From SimpleC.EE.CAV.verify_20260625_08144527185_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p027_filp_case.
Local Open Scope sac.

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  rewrite (CharArray.seg_empty retval 0 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (((&("n")) # Int |-> len)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : retval <> 0 |- retval <> 0 => exact Hnz
      end.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      unfold char_range.
      intros k Hk.
      rewrite Zlength_nil in Hk.
      lia.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial; intros k Hk; lia.
    + dump_pre_spatial; intros k Hk; lia.
    + dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hcur_eq : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  rewrite Hcur_eq in *.
  assert (Hvalue_range : 0 <= Znth i l 0 <= 127).
  {
    match goal with
    | Hrange : char_range l |- _ => apply Hrange; lia
    end.
  }
  assert (Hvalue_flip : Znth i l 0 = flip_char (Znth i l 0)).
  {
    unfold flip_char.
    destruct (Z.leb_spec0 97 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 122);
      destruct (Z.leb_spec0 65 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 90);
      simpl; try lia; reflexivity.
  }
  assert (Hvalue_nonzero : Znth i l 0 <> 0).
  {
    match goal with
    | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        apply Hnz; lia
    end.
  }
  Exists (out_l_2 ++ Znth i l 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1) (out_l_2 ++ Znth i l 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : out <> 0 |- out <> 0 => exact Hnz
      end.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hlt : len < INT_MAX |- len < INT_MAX => exact Hlt
      end.
    + dump_pre_spatial.
      match goal with
      | Hlen : Zlength l = len |- Zlength l = len => exact Hlen
      end.
    + dump_pre_spatial.
      match goal with
      | Hrange : char_range l |- char_range l => exact Hrange
      end.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      unfold char_range.
      intros k Hk.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hrange : char_range out_l_2 |- _ => apply Hrange; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_range.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
          exact Hnz
      end.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 = flip_char (Znth k l 0) |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_flip.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 <> 0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_nonzero.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_2 : p027_filp_case_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hcur_eq : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  rewrite Hcur_eq in *.
  assert (Hcur_range : 0 <= Znth i l 0 <= 127).
  {
    match goal with
    | Hrange : char_range l |- _ => apply Hrange; lia
    end.
  }
  assert (Hsigned_eq : signed_last_nbits (Znth i l 0) 8 = Znth i l 0).
  {
    rewrite signed_last_nbits_eq.
    - reflexivity.
    - lia.
    - change (2 ^ (8 - 1)) with 128.
      lia.
  }
  assert (Hvalue_range : 0 <= signed_last_nbits (Znth i l 0) 8 <= 127).
  { rewrite Hsigned_eq. exact Hcur_range. }
  assert (Hvalue_flip : signed_last_nbits (Znth i l 0) 8 = flip_char (Znth i l 0)).
  {
    rewrite Hsigned_eq.
    unfold flip_char.
    destruct (Z.leb_spec0 97 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 122);
      destruct (Z.leb_spec0 65 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 90);
      simpl; try lia; reflexivity.
  }
  assert (Hvalue_nonzero : signed_last_nbits (Znth i l 0) 8 <> 0).
  {
    rewrite Hsigned_eq.
    match goal with
    | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        apply Hnz; lia
    end.
  }
  Exists (out_l_2 ++ signed_last_nbits (Znth i l 0) 8 :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1)
      (out_l_2 ++ signed_last_nbits (Znth i l 0) 8 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : out <> 0 |- out <> 0 => exact Hnz
      end.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hlt : len < INT_MAX |- len < INT_MAX => exact Hlt
      end.
    + dump_pre_spatial.
      match goal with
      | Hlen : Zlength l = len |- Zlength l = len => exact Hlen
      end.
    + dump_pre_spatial.
      match goal with
      | Hrange : char_range l |- char_range l => exact Hrange
      end.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      unfold char_range.
      intros k Hk.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hrange : char_range out_l_2 |- _ => apply Hrange; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_range.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
          exact Hnz
      end.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 = flip_char (Znth k l 0) |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_flip.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 <> 0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_nonzero.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_3 : p027_filp_case_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hcur_eq : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  rewrite Hcur_eq in *.
  assert (Hcur_range : 0 <= Znth i l 0 <= 127).
  {
    match goal with
    | Hrange : char_range l |- _ => apply Hrange; lia
    end.
  }
  assert (Hsigned_eq : signed_last_nbits (Znth i l 0) 8 = Znth i l 0).
  {
    rewrite signed_last_nbits_eq.
    - reflexivity.
    - lia.
    - change (2 ^ (8 - 1)) with 128.
      lia.
  }
  assert (Hvalue_range : 0 <= signed_last_nbits (Znth i l 0) 8 <= 127).
  { rewrite Hsigned_eq. exact Hcur_range. }
  assert (Hvalue_flip : signed_last_nbits (Znth i l 0) 8 = flip_char (Znth i l 0)).
  {
    rewrite Hsigned_eq.
    unfold flip_char.
    destruct (Z.leb_spec0 97 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 122);
      destruct (Z.leb_spec0 65 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 90);
      simpl; try lia; reflexivity.
  }
  assert (Hvalue_nonzero : signed_last_nbits (Znth i l 0) 8 <> 0).
  {
    rewrite Hsigned_eq.
    match goal with
    | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        apply Hnz; lia
    end.
  }
  Exists (out_l_2 ++ signed_last_nbits (Znth i l 0) 8 :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1)
      (out_l_2 ++ signed_last_nbits (Znth i l 0) 8 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : out <> 0 |- out <> 0 => exact Hnz
      end.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hlt : len < INT_MAX |- len < INT_MAX => exact Hlt
      end.
    + dump_pre_spatial.
      match goal with
      | Hlen : Zlength l = len |- Zlength l = len => exact Hlen
      end.
    + dump_pre_spatial.
      match goal with
      | Hrange : char_range l |- char_range l => exact Hrange
      end.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      unfold char_range.
      intros k Hk.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hrange : char_range out_l_2 |- _ => apply Hrange; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_range.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
          exact Hnz
      end.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 = flip_char (Znth k l 0) |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_flip.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 <> 0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_nonzero.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_4 : p027_filp_case_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hcur_eq : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  rewrite Hcur_eq in *.
  assert (Hvalue_range : 0 <= Znth i l 0 + 32 <= 127) by lia.
  assert (Hvalue_flip : Znth i l 0 + 32 = flip_char (Znth i l 0)).
  {
    unfold flip_char.
    destruct (Z.leb_spec0 97 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 122);
      destruct (Z.leb_spec0 65 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 90);
      simpl; try lia; reflexivity.
  }
  assert (Hvalue_nonzero : Znth i l 0 + 32 <> 0) by lia.
  Exists (out_l_2 ++ (Znth i l 0 + 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1) (out_l_2 ++ (Znth i l 0 + 32) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : out <> 0 |- out <> 0 => exact Hnz
      end.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hlt : len < INT_MAX |- len < INT_MAX => exact Hlt
      end.
    + dump_pre_spatial.
      match goal with
      | Hlen : Zlength l = len |- Zlength l = len => exact Hlen
      end.
    + dump_pre_spatial.
      match goal with
      | Hrange : char_range l |- char_range l => exact Hrange
      end.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      unfold char_range.
      intros k Hk.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hrange : char_range out_l_2 |- _ => apply Hrange; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_range.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
          exact Hnz
      end.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 = flip_char (Znth k l 0) |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_flip.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 <> 0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_nonzero.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_5 : p027_filp_case_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hcur_eq : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  rewrite Hcur_eq in *.
  assert (Hvalue_range : 0 <= Znth i l 0 - 32 <= 127) by lia.
  assert (Hvalue_flip : Znth i l 0 - 32 = flip_char (Znth i l 0)).
  {
    unfold flip_char.
    destruct (Z.leb_spec0 97 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 122);
      destruct (Z.leb_spec0 65 (Znth i l 0));
      destruct (Z.leb_spec0 (Znth i l 0) 90);
      simpl; try lia; reflexivity.
  }
  assert (Hvalue_nonzero : Znth i l 0 - 32 <> 0) by lia.
  Exists (out_l_2 ++ (Znth i l 0 - 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1) (out_l_2 ++ (Znth i l 0 - 32) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : out <> 0 |- out <> 0 => exact Hnz
      end.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hlt : len < INT_MAX |- len < INT_MAX => exact Hlt
      end.
    + dump_pre_spatial.
      match goal with
      | Hlen : Zlength l = len |- Zlength l = len => exact Hlen
      end.
    + dump_pre_spatial.
      match goal with
      | Hrange : char_range l |- char_range l => exact Hrange
      end.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      unfold char_range.
      intros k Hk.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hrange : char_range out_l_2 |- _ => apply Hrange; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_range.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
          exact Hnz
      end.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 = flip_char (Znth k l 0) |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_flip.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 <> 0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact Hvalue_nonzero.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_3 : p027_filp_case_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hout_nonzero : out <> 0).
  {
    match goal with
    | Hnz : out <> 0 |- _ => exact Hnz
    end.
  }
  assert (Hlen_l : Zlength l = len).
  {
    match goal with
    | Hlen : Zlength l = len |- _ => exact Hlen
    end.
  }
  assert (Hlen_out : Zlength out_l_2 = len).
  {
    match goal with
    | Hlen : Zlength out_l_2 = len |- _ => exact Hlen
    end.
  }
  assert (Hrange_l : char_range l).
  {
    match goal with
    | Hrange : char_range l |- _ => exact Hrange
    end.
  }
  assert (Hrange_out : char_range out_l_2).
  {
    match goal with
    | Hrange : char_range out_l_2 |- _ => exact Hrange
    end.
  }
  assert (Hnz_l : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0).
  {
    match goal with
    | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        exact Hnz
    end.
  }
  assert (Hpoint : forall k : Z, 0 <= k < len -> Znth k out_l_2 0 = flip_char (Znth k l 0)).
  {
    intros k Hk.
    match goal with
    | Hpt : forall k : Z, 0 <= k < Zlength out_l_2 -> Znth k out_l_2 0 = flip_char (Znth k l 0) |- _ =>
        apply Hpt; rewrite Hlen_out; exact Hk
    end.
  }
  assert (Hnz_out : forall k : Z, 0 <= k < len -> Znth k out_l_2 0 <> 0).
  {
    intros k Hk.
    match goal with
    | Hnz : forall k : Z, 0 <= k < Zlength out_l_2 -> Znth k out_l_2 0 <> 0 |- _ =>
        apply Hnz; rewrite Hlen_out; exact Hk
    end.
  }
  assert (Hstring_len : forall xs : list Z, String.length (string_bridge.string_of_list xs) = length xs).
  {
    induction xs; simpl; auto.
  }
  assert (Hget_string : forall xs n,
    String.get n (string_bridge.string_of_list xs) =
      match nth_error xs n with
      | Some z => Some (string_bridge.ascii_of z)
      | None => None
      end).
  {
    induction xs as [|a xs IH]; intros [|n]; simpl; auto.
  }
  assert (HZnth_nth_error : forall (xs : list Z) (n : nat) (z d : Z),
    nth_error xs n = Some z -> Znth (Z.of_nat n) xs d = z).
  {
    induction xs as [|a xs IH]; intros [|n] z d Hnth; simpl in Hnth; inversion Hnth; subst.
    - unfold Znth; simpl; reflexivity.
    - rewrite Znth_cons by lia.
      replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
      eapply IH; eauto.
  }
  assert (Hnth_error_Znth : forall (xs : list Z) (n : nat) (d : Z),
    (n < length xs)%nat -> nth_error xs n = Some (Znth (Z.of_nat n) xs d)).
  {
    induction xs as [|a xs IH]; intros [|n] d Hn; simpl in Hn; try lia.
    - unfold Znth; simpl; reflexivity.
    - simpl.
      rewrite Znth_cons by lia.
      replace (Z.pos (Pos.of_succ_nat n) - 1) with (Z.of_nat n) by lia.
      apply IH.
      lia.
  }
  assert (Hascii_nat : forall z, 0 <= z <= 127 -> nat_of_ascii (string_bridge.ascii_of z) = Z.to_nat z).
  {
    intros z Hz.
    unfold string_bridge.ascii_of.
    rewrite nat_ascii_embedding; lia.
  }
  assert (Hflip_low : forall z,
    0 <= z <= 127 -> IsLow (string_bridge.ascii_of z) ->
    string_bridge.ascii_of (flip_char z) = Upper (string_bridge.ascii_of z)).
  {
    intros z Hz Hlow.
    assert (Hzlow : 97 <= z <= 122).
    {
      unfold IsLow in Hlow.
      rewrite Hascii_nat in Hlow by exact Hz.
      change (nat_of_ascii "a") with 97%nat in Hlow.
      change (nat_of_ascii "z") with 122%nat in Hlow.
      lia.
    }
    unfold flip_char.
    destruct (Z.leb_spec0 97 z); [|lia].
    destruct (Z.leb_spec0 z 122); [|lia].
    simpl.
    unfold Upper, string_bridge.ascii_of.
    rewrite nat_ascii_embedding by lia.
    change (nat_of_ascii "a") with 97%nat.
    change (nat_of_ascii "z") with 122%nat.
    destruct (Nat.leb_spec0 97%nat (Z.to_nat z)); [|lia].
    destruct (Nat.leb_spec0 (Z.to_nat z) 122%nat); [|lia].
    simpl.
    f_equal.
    lia.
  }
  assert (Hflip_up : forall z,
    0 <= z <= 127 -> IsUp (string_bridge.ascii_of z) ->
    string_bridge.ascii_of (flip_char z) = Lower (string_bridge.ascii_of z)).
  {
    intros z Hz Hup.
    assert (Hzup : 65 <= z <= 90).
    {
      unfold IsUp in Hup.
      rewrite Hascii_nat in Hup by exact Hz.
      change (nat_of_ascii "A") with 65%nat in Hup.
      change (nat_of_ascii "Z") with 90%nat in Hup.
      lia.
    }
    unfold flip_char.
    destruct (Z.leb_spec0 97 z).
    - destruct (Z.leb_spec0 z 122); simpl; lia.
    - simpl.
      destruct (Z.leb_spec0 65 z); [|lia].
      destruct (Z.leb_spec0 z 90); [|lia].
      simpl.
      unfold Lower, string_bridge.ascii_of.
      rewrite nat_ascii_embedding by lia.
      change (nat_of_ascii "A") with 65%nat.
      change (nat_of_ascii "Z") with 90%nat.
      destruct (Nat.leb_spec0 65%nat (Z.to_nat z)); [|lia].
      destruct (Nat.leb_spec0 (Z.to_nat z) 90%nat); [|lia].
      simpl.
      f_equal.
      lia.
  }
  assert (Hflip_same : forall z,
    0 <= z <= 127 -> ~ IsLow (string_bridge.ascii_of z) -> ~ IsUp (string_bridge.ascii_of z) ->
    string_bridge.ascii_of (flip_char z) = string_bridge.ascii_of z).
  {
    intros z Hz Hnotlow Hnotup.
    assert (HnotlowZ : ~ 97 <= z <= 122).
    {
      intros Hzlow.
      apply Hnotlow.
      unfold IsLow.
      rewrite Hascii_nat by exact Hz.
      change (nat_of_ascii "a") with 97%nat.
      change (nat_of_ascii "z") with 122%nat.
      lia.
    }
    assert (HnotupZ : ~ 65 <= z <= 90).
    {
      intros Hzup.
      apply Hnotup.
      unfold IsUp.
      rewrite Hascii_nat by exact Hz.
      change (nat_of_ascii "A") with 65%nat.
      change (nat_of_ascii "Z") with 90%nat.
      lia.
    }
    assert (Hflipz : flip_char z = z).
    {
      unfold flip_char.
      destruct (Z.leb_spec0 97 z);
        destruct (Z.leb_spec0 z 122);
        simpl; try (exfalso; apply HnotlowZ; lia).
      all: destruct (Z.leb_spec0 65 z);
        destruct (Z.leb_spec0 z 90);
        simpl; try (exfalso; apply HnotupZ; lia);
        reflexivity.
    }
    rewrite Hflipz.
    reflexivity.
  }
  assert (Hspec : problem_27_spec l out_l_2).
  {
    unfold problem_27_spec.
    split.
    - rewrite !Hstring_len.
      apply Nat2Z.inj.
      rewrite <- !Zlength_correct.
      lia.
    - intros n c Hn Hget.
      rewrite Hget_string in Hget.
      destruct (nth_error l n) as [z|] eqn:Hnth; inversion Hget; subst c; clear Hget.
      rewrite Hstring_len in Hn.
      apply Nat2Z.inj_lt in Hn.
      rewrite <- Zlength_correct in Hn.
      assert (Hidx : 0 <= Z.of_nat n < len) by lia.
      assert (Hnth_z : Znth (Z.of_nat n) l 0 = z).
      { eapply HZnth_nth_error; eauto. }
      assert (Hzrange : 0 <= z <= 127).
      {
        rewrite <- Hnth_z.
        apply Hrange_l.
        rewrite Hlen_l.
        exact Hidx.
      }
      assert (Hnout : (n < length out_l_2)%nat).
      {
        apply Nat2Z.inj_lt.
        rewrite <- Zlength_correct.
        lia.
      }
      assert (Hout_get :
        String.get n (string_bridge.string_of_list out_l_2) =
        Some (string_bridge.ascii_of (flip_char z))).
      {
        rewrite Hget_string.
        rewrite (Hnth_error_Znth out_l_2 n 0) by exact Hnout.
        rewrite Hpoint by exact Hidx.
        rewrite Hnth_z.
        reflexivity.
      }
      split.
      + intros Hlow.
        rewrite Hout_get.
        f_equal.
        apply Hflip_low; assumption.
      + split.
        * intros Hup.
          rewrite Hout_get.
          f_equal.
          apply Hflip_up; assumption.
        * intros [Hnotlow Hnotup].
          rewrite Hout_get.
          f_equal.
          apply Hflip_same; assumption.
  }
  Exists out_l_2.
  rewrite Hlen_out.
  rewrite CharArray.undef_seg_empty.
  sep_apply (CharArray.seg_to_full out 0 (len + 1) (out_l_2 ++ 0 :: nil)).
  replace (out + 0 * sizeof ( CHAR )) with out by lia.
  replace (len + 1 - 0) with (len + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (len + 1) (out_l_2 ++ 0 :: nil)).
    cancel (((&("i")) # Int |-> len)).
  - split_pures.
    + dump_pre_spatial; exact Hout_nonzero.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hlt : len < INT_MAX |- len < INT_MAX => exact Hlt
      end.
    + dump_pre_spatial; exact Hlen_l.
    + dump_pre_spatial; exact Hrange_l.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; exact Hrange_out.
    + dump_pre_spatial; exact Hnz_l.
    + dump_pre_spatial; exact Hpoint.
    + dump_pre_spatial; exact Hnz_out.
    + dump_pre_spatial; exact Hspec.
Qed.
