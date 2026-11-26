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
From SimpleC.EE.CAV.verify_20260710_10024210005_p144_simplify Require Import p144_simplify_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p144_simplify.
Local Open Scope sac.

Lemma proof_of_p144_simplify_safety_wit_7 : p144_simplify_safety_wit_7.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      pose proof Hfp as Hfp_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hsafe : fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  match goal with
  | Hneq47 : Znth i (app lx (cons 0 nil)) 0 <> 47 |- _ =>
      assert (Hi_lt_sx : i < sx) by
          (destruct (Z_lt_ge_dec i sx) as [Hlt | Hge]; [exact Hlt |];
           assert (i = sx) by lia;
           subst i;
           rewrite app_Znth1 in Hneq47 by lia;
           congruence)
  end.
  assert (Hi_lx : i < Zlength lx) by lia.
  assert (Hdigit : 48 <= Znth i lx 0 <= 57) by
      (specialize (Hdigits_pre i);
       unfold digit_char in Hdigits_pre;
       apply Hdigits_pre;
       lia).
  destruct Hdigit as [Hdigit_lo Hdigit_hi].
  entailer!; rewrite app_Znth1 by lia; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hneq47 : Znth i (app lx (cons 0 nil)) 0 <> 47 |- _ =>
      assert (Hi_lt_sx : i < sx) by
          (destruct (Z_lt_ge_dec i sx) as [Hlt | Hge]; [exact Hlt |];
           assert (i = sx) by lia;
           subst i;
           rewrite app_Znth1 in Hneq47 by lia;
           congruence)
  end.
  assert (Hi_lx : i < Zlength lx) by lia.
  assert (Hdigit : 48 <= Znth i lx 0 <= 57) by
      (specialize (Hdigits_pre i);
       unfold digit_char in Hdigits_pre;
       apply Hdigits_pre;
       lia).
  destruct Hdigit as [Hdigit_lo Hdigit_hi].
  entailer!; rewrite app_Znth1 by lia; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_9 : p144_simplify_safety_wit_9.
Proof.
  pre_process.
  match goal with
  | Hsafe: fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  entailer!; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_15 : p144_simplify_safety_wit_15.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hsafe : fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  assert (Hi_lx : i < Zlength lx) by lia.
  assert (Hdigit : 48 <= Znth i lx 0 <= 57) by
      (specialize (Hdigits_post i);
       unfold digit_char in Hdigits_post;
       apply Hdigits_post;
       lia).
  destruct Hdigit as [Hdigit_lo Hdigit_hi].
  entailer!; rewrite app_Znth1 by lia; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_16 : p144_simplify_safety_wit_16.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  assert (Hi_lx : i < Zlength lx) by lia.
  assert (Hdigit : 48 <= Znth i lx 0 <= 57) by
      (specialize (Hdigits_post i);
       unfold digit_char in Hdigits_post;
       apply Hdigits_post;
       lia).
  destruct Hdigit as [Hdigit_lo Hdigit_hi].
  entailer!; rewrite app_Znth1 by lia; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_17 : p144_simplify_safety_wit_17.
Proof.
  pre_process.
  match goal with
  | Hsafe: fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  entailer!; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_23 : p144_simplify_safety_wit_23.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hsafe : fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  match goal with
  | Hneq47 : Znth i (app ln (cons 0 nil)) 0 <> 47 |- _ =>
      assert (Hi_lt_sn : i < sn) by
          (destruct (Z_lt_ge_dec i sn) as [Hlt | Hge]; [exact Hlt |];
           assert (i = sn) by lia;
           subst i;
           rewrite app_Znth1 in Hneq47 by lia;
           congruence)
  end.
  assert (Hi_ln : i < Zlength ln) by lia.
  assert (Hdigit : 48 <= Znth i ln 0 <= 57) by
      (specialize (Hdigits_pre i);
       unfold digit_char in Hdigits_pre;
       apply Hdigits_pre;
       lia).
  destruct Hdigit as [Hdigit_lo Hdigit_hi].
  entailer!; rewrite app_Znth1 by lia; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_24 : p144_simplify_safety_wit_24.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hneq47 : Znth i (app ln (cons 0 nil)) 0 <> 47 |- _ =>
      assert (Hi_lt_sn : i < sn) by
          (destruct (Z_lt_ge_dec i sn) as [Hlt | Hge]; [exact Hlt |];
           assert (i = sn) by lia;
           subst i;
           rewrite app_Znth1 in Hneq47 by lia;
           congruence)
  end.
  assert (Hi_ln : i < Zlength ln) by lia.
  assert (Hdigit : 48 <= Znth i ln 0 <= 57) by
      (specialize (Hdigits_pre i);
       unfold digit_char in Hdigits_pre;
       apply Hdigits_pre;
       lia).
  destruct Hdigit as [Hdigit_lo Hdigit_hi].
  entailer!; rewrite app_Znth1 by lia; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_25 : p144_simplify_safety_wit_25.
Proof.
  pre_process.
  match goal with
  | Hsafe: fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  entailer!; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_31 : p144_simplify_safety_wit_31.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hsafe : fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  assert (Hi_ln : i < Zlength ln) by lia.
  assert (Hdigit : 48 <= Znth i ln 0 <= 57) by
      (specialize (Hdigits_post i);
       unfold digit_char in Hdigits_post;
       apply Hdigits_post;
       lia).
  destruct Hdigit as [Hdigit_lo Hdigit_hi].
  entailer!; rewrite app_Znth1 by lia; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_32 : p144_simplify_safety_wit_32.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  assert (Hi_ln : i < Zlength ln) by lia.
  assert (Hdigit : 48 <= Znth i ln 0 <= 57) by
      (specialize (Hdigits_post i);
       unfold digit_char in Hdigits_post;
       apply Hdigits_post;
       lia).
  destruct Hdigit as [Hdigit_lo Hdigit_hi].
  entailer!; rewrite app_Znth1 by lia; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_33 : p144_simplify_safety_wit_33.
Proof.
  pre_process.
  match goal with
  | Hsafe: fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  entailer!; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_37 : p144_simplify_safety_wit_37.
Proof.
  pre_process.
  match goal with
  | Hsafe: fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  entailer!; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_38 : p144_simplify_safety_wit_38.
Proof.
  pre_process.
  match goal with
  | Hsafe: fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  entailer!; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_39 : p144_simplify_safety_wit_39.
Proof.
  pre_process.
  match goal with
  | Hsafe: fraction_values_safe ax bx cn dn |- _ =>
      unfold fraction_values_safe in Hsafe;
      destruct Hsafe as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]]
  end.
  entailer!; nia.
Qed.

Lemma proof_of_p144_simplify_entail_wit_1 : p144_simplify_entail_wit_1.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      pose proof Hfp as Hfp_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hfn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hfn as Hfn_saved;
      unfold fraction_parts in Hfn;
      destruct Hfn as [Hsn [Hslash_n [Hdigits_pre_n [Hdigits_post_n [Hcn [Hdn [Hprefix_n [Hsuffix_n [Hnum_n Hden_n]]]]]]]]]
  end.
  entailer!;
    try (rewrite H; reflexivity);
    try (change (sublist 0 0 lx) with (@nil Z); reflexivity).
Qed. 

Lemma proof_of_p144_simplify_entail_wit_2 : p144_simplify_entail_wit_2.
Proof.
  pre_process.
  pose proof H11 as Hfp_saved.
  pose proof H12 as Hfn_saved.
  pose proof H13 as Hsafe_saved.
  unfold fraction_parts in H11.
  destruct H11 as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]].
  unfold fraction_values_safe in H13.
  destruct H13 as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]].
  assert (Hi_lt_sx : i < sx) by
      (destruct (Z_lt_ge_dec i sx) as [Hlt | Hge]; [exact Hlt |];
       assert (i = sx) by lia;
       subst i;
       rewrite app_Znth1 in H by lia;
       congruence).
  assert (Hi_lx : i < Zlength lx) by lia.
  assert (Hsub : sublist 0 (i + 1) lx = sublist 0 i lx ++ Znth i lx 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i lx) by lia.
    rewrite (sublist_single 0 i lx) by lia.
    reflexivity.
  }
  assert (Happend_last : forall l acc z,
      parse_digits_z_aux (l ++ z :: nil) acc = parse_digits_z_aux l acc * 10 + digit_value z).
  {
    induction l as [|x xs IH]; intros acc z; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Hparse_step :
      ((a * 10) + (Znth i (app lx (cons 0 nil)) 0 - 48)) =
      parse_digits (sublist 0 (i + 1) lx)).
  {
    rewrite app_Znth1 by lia.
    rewrite Hsub.
    rewrite H16.
    unfold parse_digits.
    rewrite Happend_last.
    reflexivity.
  }
  assert (Hrange_step : 0 <= parse_digits (sublist 0 (i + 1) lx) <= ax).
  {
    apply Hprefix. lia.
  }
  entailer!.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_3 : p144_simplify_entail_wit_3.
Proof.
  pre_process.
  pose proof H11 as Hfp_saved.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hchar : Znth i (app lx (cons 0 nil)) 0 = 47 |- _ =>
      assert (Hi_eq_sx : i = sx) by
          (destruct (Z_lt_ge_dec i sx) as [Hlt | Hge];
           [ assert (48 <= Znth i lx 0 <= 57) by
                 (specialize (Hdigits_pre i);
                  unfold digit_char in Hdigits_pre;
                  apply Hdigits_pre;
                  lia);
             rewrite app_Znth1 in Hchar by lia;
             lia
           | lia ])
  end.
  subst i.
  assert (Ha_eq_ax : a = ax) by
      (transitivity (parse_digits (sublist 0 sx lx));
       [exact H16 | symmetry; exact Hax]).
  entailer!;
    try exact Hfp_saved;
    try (rewrite Ha_eq_ax; reflexivity).
Qed. 

Lemma proof_of_p144_simplify_entail_wit_4 : p144_simplify_entail_wit_4.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      pose proof Hfp as Hfp_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hfn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hfn as Hfn_saved;
      unfold fraction_parts in Hfn;
      destruct Hfn as [Hsn [Hslash_n [Hdigits_pre_n [Hdigits_post_n [Hcn [Hdn [Hprefix_n [Hsuffix_n [Hnum_n Hden_n]]]]]]]]]
  end.
  entailer!.
  rewrite H12.
  rewrite (Zsublist_nil lx (sx + 1) (sx + 1)) by lia.
  reflexivity.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_5 : p144_simplify_entail_wit_5.
Proof.
  pre_process.
  pose proof H11 as Hfp_saved.
  pose proof H12 as Hfn_saved.
  pose proof H13 as Hsafe_saved.
  unfold fraction_parts in H11.
  destruct H11 as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]].
  unfold fraction_values_safe in H13.
  destruct H13 as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]].
  assert (Hi_lx : i < Zlength lx) by lia.
  assert (Hsub : sublist (sx + 1) (i + 1) lx = sublist (sx + 1) i lx ++ Znth i lx 0 :: nil).
  {
    rewrite (sublist_split (sx + 1) (i + 1) i lx) by lia.
    rewrite (sublist_single (sx + 1) i lx) by lia.
    rewrite (Znth_indep lx i (sx + 1) 0) by lia.
    reflexivity.
  }
  assert (Happend_last : forall l acc z,
      parse_digits_z_aux (l ++ z :: nil) acc = parse_digits_z_aux l acc * 10 + digit_value z).
  {
    induction l as [|x xs IH]; intros acc z; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Hparse_step :
      ((b * 10) + (Znth i (app lx (cons 0 nil)) 0 - 48)) =
      parse_digits (sublist (sx + 1) (i + 1) lx)).
  {
    rewrite app_Znth1 by lia.
    rewrite Hsub.
    rewrite H16.
    unfold parse_digits.
    rewrite Happend_last.
    reflexivity.
  }
  assert (Hrange_step : 0 <= parse_digits (sublist (sx + 1) (i + 1) lx) <= bx).
  {
    apply Hsuffix. lia.
  }
  entailer!.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_6 : p144_simplify_entail_wit_6.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      pose proof Hfp as Hfp_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre [Hdigits_post [Hax [Hbx [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  assert (Hi_eq_lenx : i = lenx) by lia.
  subst i.
  rewrite H0 in Hbx.
  match goal with
  | Hb : b = parse_digits (sublist (sx + 1) lenx lx) |- _ =>
      assert (Hb_eq_bx : b = bx) by
          (rewrite Hb; symmetry; exact Hbx)
  end.
  entailer!;
    try exact Hfp_saved;
    try (rewrite Hb_eq_bx; reflexivity).
Qed. 

Lemma proof_of_p144_simplify_entail_wit_7 : p144_simplify_entail_wit_7.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      pose proof Hfp as Hfn_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      pose proof Hfp as Hfp_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash_x [Hdigits_pre_x [Hdigits_post_x [Hax [Hbx [Hprefix_x [Hsuffix_x [Hnum_x Hden_x]]]]]]]]]
  end.
  entailer!;
    try (rewrite H; reflexivity);
    try (change (sublist 0 0 ln) with (@nil Z); reflexivity).
Qed. 

Lemma proof_of_p144_simplify_entail_wit_8 : p144_simplify_entail_wit_8.
Proof.
  pre_process.
  pose proof H11 as Hfp_saved.
  pose proof H12 as Hfn_saved.
  pose proof H13 as Hsafe_saved.
  unfold fraction_parts in H12.
  destruct H12 as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]].
  unfold fraction_values_safe in H13.
  destruct H13 as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]].
  assert (Hi_lt_sn : i < sn) by
      (destruct (Z_lt_ge_dec i sn) as [Hlt | Hge]; [exact Hlt |];
       assert (i = sn) by lia;
       subst i;
       rewrite app_Znth1 in H by lia;
       congruence).
  assert (Hi_ln : i < Zlength ln) by lia.
  assert (Hsub : sublist 0 (i + 1) ln = sublist 0 i ln ++ Znth i ln 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i ln) by lia.
    rewrite (sublist_single 0 i ln) by lia.
    reflexivity.
  }
  assert (Happend_last : forall l acc z,
      parse_digits_z_aux (l ++ z :: nil) acc = parse_digits_z_aux l acc * 10 + digit_value z).
  {
    induction l as [|x xs IH]; intros acc z; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Hparse_step :
      ((c * 10) + (Znth i (app ln (cons 0 nil)) 0 - 48)) =
      parse_digits (sublist 0 (i + 1) ln)).
  {
    rewrite app_Znth1 by lia.
    rewrite Hsub.
    rewrite H16.
    unfold parse_digits.
    rewrite Happend_last.
    reflexivity.
  }
  assert (Hrange_step : 0 <= parse_digits (sublist 0 (i + 1) ln) <= cn).
  {
    apply Hprefix. lia.
  }
  entailer!.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_9 : p144_simplify_entail_wit_9.
Proof.
  pre_process.
  pose proof H12 as Hfn_saved.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hchar : Znth i (app ln (cons 0 nil)) 0 = 47 |- _ =>
      assert (Hi_eq_sn : i = sn) by
          (destruct (Z_lt_ge_dec i sn) as [Hlt | Hge];
           [ assert (48 <= Znth i ln 0 <= 57) by
                 (specialize (Hdigits_pre i);
                  unfold digit_char in Hdigits_pre;
                  apply Hdigits_pre;
                  lia);
             rewrite app_Znth1 in Hchar by lia;
             lia
           | lia ])
  end.
  subst i.
  assert (Hc_eq_cn : c = cn) by
      (transitivity (parse_digits (sublist 0 sn ln));
       [exact H16 | symmetry; exact Hcn]).
  entailer!;
    try exact Hfn_saved;
    try (rewrite Hc_eq_cn; reflexivity).
Qed. 

Lemma proof_of_p144_simplify_entail_wit_10 : p144_simplify_entail_wit_10.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      pose proof Hfp as Hfn_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      pose proof Hfp as Hfp_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash_x [Hdigits_pre_x [Hdigits_post_x [Hax [Hbx [Hprefix_x [Hsuffix_x [Hnum_x Hden_x]]]]]]]]]
  end.
  entailer!.
  rewrite H12.
  rewrite (Zsublist_nil ln (sn + 1) (sn + 1)) by lia.
  reflexivity.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_11 : p144_simplify_entail_wit_11.
Proof.
  pre_process.
  pose proof H11 as Hfp_saved.
  pose proof H12 as Hfn_saved.
  pose proof H13 as Hsafe_saved.
  unfold fraction_parts in H12.
  destruct H12 as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]].
  unfold fraction_values_safe in H13.
  destruct H13 as [[Haxlo Haxhi] [[Hbxlo Hbxhi] [[Hcnlo Hcnhi] [Hdnlo Hdnhi]]]].
  assert (Hi_ln : i < Zlength ln) by lia.
  assert (Hsub : sublist (sn + 1) (i + 1) ln = sublist (sn + 1) i ln ++ Znth i ln 0 :: nil).
  {
    rewrite (sublist_split (sn + 1) (i + 1) i ln) by lia.
    rewrite (sublist_single (sn + 1) i ln) by lia.
    rewrite (Znth_indep ln i (sn + 1) 0) by lia.
    reflexivity.
  }
  assert (Happend_last : forall l acc z,
      parse_digits_z_aux (l ++ z :: nil) acc = parse_digits_z_aux l acc * 10 + digit_value z).
  {
    induction l as [|x xs IH]; intros acc z; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Hparse_step :
      ((d * 10) + (Znth i (app ln (cons 0 nil)) 0 - 48)) =
      parse_digits (sublist (sn + 1) (i + 1) ln)).
  {
    rewrite app_Znth1 by lia.
    rewrite Hsub.
    rewrite H16.
    unfold parse_digits.
    rewrite Happend_last.
    reflexivity.
  }
  assert (Hrange_step : 0 <= parse_digits (sublist (sn + 1) (i + 1) ln) <= dn).
  {
    apply Hsuffix. lia.
  }
  entailer!.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_12 : p144_simplify_entail_wit_12.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      pose proof Hfp as Hfn_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  assert (Hi_eq_lenn : i = lenn) by lia.
  subst i.
  rewrite H1 in Hdn.
  match goal with
  | Hd : d = parse_digits (sublist (sn + 1) lenn ln) |- _ =>
      assert (Hd_eq_dn : d = dn) by
          (rewrite Hd; symmetry; exact Hdn)
  end.
  entailer!;
    try exact Hfn_saved;
    try (rewrite Hd_eq_dn; reflexivity).
Qed. 

Lemma proof_of_p144_simplify_return_wit_1 : p144_simplify_return_wit_1.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      pose proof Hfp as Hfp_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre_x [Hdigits_post_x [Hax [Hbx [Hprefix_x [Hsuffix_x [Hnum_x Hden_x]]]]]]]]]
  end.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      pose proof Hfp as Hfn_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash_n [Hdigits_pre_n [Hdigits_post_n [Hcn [Hdn [Hprefix_n [Hsuffix_n [Hnum_n Hden_n]]]]]]]]]
  end.
  assert (Hnzx : forall k, 0 <= k < lenx -> Znth k lx 0 <> 0).
  {
    intros k Hk.
    destruct (Z_lt_ge_dec k sx) as [Hlt | Hge].
    - specialize (Hdigits_pre_x k).
      unfold digit_char in Hdigits_pre_x.
      lia.
    - destruct (Z.eq_dec k sx) as [-> | Hneq].
      + rewrite Hslash. lia.
      + assert (sx < k) by lia.
        specialize (Hdigits_post_x k).
        unfold digit_char in Hdigits_post_x.
        lia.
  }
  assert (Hnzn : forall k, 0 <= k < lenn -> Znth k ln 0 <> 0).
  {
    intros k Hk.
    destruct (Z_lt_ge_dec k sn) as [Hlt | Hge].
    - specialize (Hdigits_pre_n k).
      unfold digit_char in Hdigits_pre_n.
      lia.
    - destruct (Z.eq_dec k sn) as [-> | Hneq].
      + rewrite Hslash_n. lia.
      + assert (sn < k) by lia.
        specialize (Hdigits_post_n k).
        unfold digit_char in Hdigits_post_n.
        lia.
  }
  entailer!.
  unfold problem_144_spec, string_bridge.bool_of.
  exists sx, sn, ax, bx, cn, dn.
  split; [exact Hfp_saved |].
  split; [exact Hfn_saved |].
  change ((0 =? 1)%Z) with false.
  symmetry.
  apply Z.eqb_neq.
  exact H.
Qed. 

Lemma proof_of_p144_simplify_return_wit_2 : p144_simplify_return_wit_2.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      pose proof Hfp as Hfp_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsx [Hslash [Hdigits_pre_x [Hdigits_post_x [Hax [Hbx [Hprefix_x [Hsuffix_x [Hnum_x Hden_x]]]]]]]]]
  end.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      pose proof Hfp as Hfn_saved;
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash_n [Hdigits_pre_n [Hdigits_post_n [Hcn [Hdn [Hprefix_n [Hsuffix_n [Hnum_n Hden_n]]]]]]]]]
  end.
  assert (Hnzx : forall k, 0 <= k < lenx -> Znth k lx 0 <> 0).
  {
    intros k Hk.
    destruct (Z_lt_ge_dec k sx) as [Hlt | Hge].
    - specialize (Hdigits_pre_x k).
      unfold digit_char in Hdigits_pre_x.
      lia.
    - destruct (Z.eq_dec k sx) as [-> | Hneq].
      + rewrite Hslash. lia.
      + assert (sx < k) by lia.
        specialize (Hdigits_post_x k).
        unfold digit_char in Hdigits_post_x.
        lia.
  }
  assert (Hnzn : forall k, 0 <= k < lenn -> Znth k ln 0 <> 0).
  {
    intros k Hk.
    destruct (Z_lt_ge_dec k sn) as [Hlt | Hge].
    - specialize (Hdigits_pre_n k).
      unfold digit_char in Hdigits_pre_n.
      lia.
    - destruct (Z.eq_dec k sn) as [-> | Hneq].
      + rewrite Hslash_n. lia.
      + assert (sn < k) by lia.
        specialize (Hdigits_post_n k).
        unfold digit_char in Hdigits_post_n.
        lia.
  }
  entailer!.
  unfold problem_144_spec, string_bridge.bool_of.
  exists sx, sn, ax, bx, cn, dn.
  split; [exact Hfp_saved |].
  split; [exact Hfn_saved |].
  change ((1 =? 1)%Z) with true.
  symmetry.
  apply Z.eqb_eq.
  exact H.
Qed. 

Lemma proof_of_p144_simplify_partial_solve_wit_5_pure : p144_simplify_partial_solve_wit_5_pure.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      destruct Hfp as [Hsn [Hslash [Hdigits_pre [Hdigits_post [Hcn [Hdn [Hprefix [Hsuffix [Hnum Hden]]]]]]]]]
  end.
  assert (Hnzn : forall k, 0 <= k < lenn -> Znth k ln 0 <> 0).
  {
    intros k Hk.
    destruct (Z_lt_ge_dec k sn) as [Hlt | Hge].
    - specialize (Hdigits_pre k).
      unfold digit_char in Hdigits_pre.
      lia.
    - destruct (Z.eq_dec k sn) as [-> | Hneq].
      + rewrite Hslash. lia.
      + assert (sn < k) by lia.
        specialize (Hdigits_post k).
        unfold digit_char in Hdigits_post.
        lia.
  }
  entailer!.
  all: try exact Hnzn.
  all: try entailer!.
  all: try (apply Hnzn; lia).
  all: try (split; [apply Hnzn; lia | apply Hnzn; lia]).
Qed. 
