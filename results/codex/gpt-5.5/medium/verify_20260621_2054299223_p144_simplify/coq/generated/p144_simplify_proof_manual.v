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
From SimpleC.EE.CAV.verify_20260621_2054299223_p144_simplify Require Import p144_simplify_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge p144_simplify.
Local Open Scope sac.

Lemma proof_of_p144_simplify_safety_wit_7 : p144_simplify_safety_wit_7.
Proof.
  pre_process.
  unfold fraction_parts in H16.
  unfold fraction_values_safe in H18.
  destruct H16 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  destruct H18 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  assert (Hi_lt_sx : i < sx).
  {
    destruct (Z.eq_dec i sx) as [-> | Hneq]; [| lia].
    rewrite app_Znth1 in H by lia.
    congruence.
  }
  assert (Hdigit : 48 <= Znth i (lx ++ 0 :: nil) 0 <= 57).
  {
    rewrite app_Znth1 by lia.
    unfold digit_char; apply (Hx_digit_pre i); lia.
  }
  assert (Ha_bound : 0 <= a <= ax).
  {
    subst a.
    apply Hax_prefix; lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Proof.
  pre_process.
  unfold fraction_parts in H16.
  destruct H16 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  assert (Hi_lt_sx : i < sx).
  {
    destruct (Z.eq_dec i sx) as [-> | Hneq]; [| lia].
    rewrite app_Znth1 in H by lia.
    congruence.
  }
  assert (Hdigit : 48 <= Znth i (lx ++ 0 :: nil) 0 <= 57).
  {
    rewrite app_Znth1 by lia.
    unfold digit_char; apply (Hx_digit_pre i); lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_9 : p144_simplify_safety_wit_9.
Proof.
  pre_process.
  unfold fraction_parts in H16.
  unfold fraction_values_safe in H18.
  destruct H16 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  destruct H18 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  assert (Hi_lt_sx : i < sx).
  {
    destruct (Z.eq_dec i sx) as [-> | Hneq]; [| lia].
    rewrite app_Znth1 in H by lia.
    congruence.
  }
  assert (Ha_bound : 0 <= a <= ax).
  {
    subst a.
    apply Hax_prefix; lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_13 : p144_simplify_safety_wit_13.
Proof.
  pre_process.
  unfold fraction_parts in H8.
  destruct H8 as (Hsx_range & _).
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_15 : p144_simplify_safety_wit_15.
Proof.
  pre_process.
  unfold fraction_parts in H14.
  unfold fraction_values_safe in H16.
  destruct H14 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  destruct H16 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  assert (Hdigit : 48 <= Znth i (lx ++ 0 :: nil) 0 <= 57).
  {
    rewrite app_Znth1 by lia.
    unfold digit_char; apply (Hx_digit_post i); lia.
  }
  assert (Hb_bound : 0 <= b <= bx).
  {
    subst b.
    apply Hbx_suffix; lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_16 : p144_simplify_safety_wit_16.
Proof.
  pre_process.
  unfold fraction_parts in H14.
  destruct H14 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  assert (Hdigit : 48 <= Znth i (lx ++ 0 :: nil) 0 <= 57).
  {
    rewrite app_Znth1 by lia.
    unfold digit_char; apply (Hx_digit_post i); lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_17 : p144_simplify_safety_wit_17.
Proof.
  pre_process.
  unfold fraction_parts in H13.
  unfold fraction_values_safe in H15.
  destruct H13 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  destruct H15 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  assert (Hb_bound : 0 <= b <= bx).
  {
    subst b.
    apply Hbx_suffix; lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_23 : p144_simplify_safety_wit_23.
Proof.
  pre_process.
  unfold fraction_parts in H15.
  unfold fraction_values_safe in H16.
  destruct H15 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  destruct H16 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  assert (Hi_lt_sn : i < sn).
  {
    destruct (Z.eq_dec i sn) as [-> | Hneq]; [| lia].
    rewrite app_Znth1 in H by lia.
    congruence.
  }
  assert (Hdigit : 48 <= Znth i (ln ++ 0 :: nil) 0 <= 57).
  {
    rewrite app_Znth1 by lia.
    unfold digit_char; apply (Hx_digit_pre i); lia.
  }
  assert (Hc_bound : 0 <= c <= cn).
  {
    subst c.
    apply Hax_prefix; lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_24 : p144_simplify_safety_wit_24.
Proof.
  pre_process.
  unfold fraction_parts in H15.
  destruct H15 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  assert (Hi_lt_sn : i < sn).
  {
    destruct (Z.eq_dec i sn) as [-> | Hneq]; [| lia].
    rewrite app_Znth1 in H by lia.
    congruence.
  }
  assert (Hdigit : 48 <= Znth i (ln ++ 0 :: nil) 0 <= 57).
  {
    rewrite app_Znth1 by lia.
    unfold digit_char; apply (Hx_digit_pre i); lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_25 : p144_simplify_safety_wit_25.
Proof.
  pre_process.
  unfold fraction_parts in H15.
  unfold fraction_values_safe in H16.
  destruct H15 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  destruct H16 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  assert (Hi_lt_sn : i < sn).
  {
    destruct (Z.eq_dec i sn) as [-> | Hneq]; [| lia].
    rewrite app_Znth1 in H by lia.
    congruence.
  }
  assert (Hc_bound : 0 <= c <= cn).
  {
    subst c.
    apply Hax_prefix; lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_29 : p144_simplify_safety_wit_29.
Proof.
  pre_process.
  unfold fraction_parts in H7.
  destruct H7 as (Hsn_range & _).
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_31 : p144_simplify_safety_wit_31.
Proof.
  pre_process.
  unfold fraction_parts in H13.
  unfold fraction_values_safe in H14.
  destruct H13 as (Hsn_range & Hsn_char & Hn_digit_pre & Hn_digit_post &
                   Hcn_def & Hdn_def & Hcn_prefix & Hdn_suffix & Hcn_pos & Hdn_pos).
  destruct H14 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  assert (Hdigit : 48 <= Znth i (ln ++ 0 :: nil) 0 <= 57).
  {
    rewrite app_Znth1 by lia.
    unfold digit_char; apply (Hn_digit_post i); lia.
  }
  assert (Hd_bound : 0 <= d <= dn).
  {
    subst d.
    apply Hdn_suffix; lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_32 : p144_simplify_safety_wit_32.
Proof.
  pre_process.
  unfold fraction_parts in H13.
  destruct H13 as (Hsn_range & Hsn_char & Hn_digit_pre & Hn_digit_post &
                   Hcn_def & Hdn_def & Hcn_prefix & Hdn_suffix & Hcn_pos & Hdn_pos).
  assert (Hdigit : 48 <= Znth i (ln ++ 0 :: nil) 0 <= 57).
  {
    rewrite app_Znth1 by lia.
    unfold digit_char; apply (Hn_digit_post i); lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_33 : p144_simplify_safety_wit_33.
Proof.
  pre_process.
  unfold fraction_parts in H12.
  unfold fraction_values_safe in H13.
  destruct H12 as (Hsn_range & Hsn_char & Hn_digit_pre & Hn_digit_post &
                   Hcn_def & Hdn_def & Hcn_prefix & Hdn_suffix & Hcn_pos & Hdn_pos).
  destruct H13 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  assert (Hd_bound : 0 <= d <= dn).
  {
    subst d.
    apply Hdn_suffix; lia.
  }
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_37 : p144_simplify_safety_wit_37.
Proof.
  pre_process.
  unfold fraction_values_safe in H7.
  destruct H7 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_38 : p144_simplify_safety_wit_38.
Proof.
  pre_process.
  unfold fraction_values_safe in H7.
  destruct H7 as (Hax_safe & Hbx_safe & Hcn_safe & Hdn_safe).
  split_pures; dump_pre_spatial; nia.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_1 : p144_simplify_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  assert (H17_copy : fraction_parts lx sx ax bx) by exact H17.
  unfold fraction_parts in H17.
  destruct H17 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H17_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; reflexivity];
      try solve [dump_pre_spatial; unfold parse_digits, parse_digits_z_aux, sublist; simpl; reflexivity].
Qed. 

Lemma proof_of_p144_simplify_entail_wit_2 : p144_simplify_entail_wit_2.
Proof.
  pre_process.
  assert (H16_copy : fraction_parts lx sx ax bx) by exact H16.
  unfold fraction_parts in H16.
  destruct H16 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  assert (Hi_lt_sx : i < sx).
  {
    destruct (Z.eq_dec i sx) as [-> | Hneq]; [| lia].
    rewrite app_Znth1 in H by lia.
    congruence.
  }
  assert (Hparse_snoc : forall l z,
    parse_digits (l ++ z :: nil) = parse_digits l * 10 + digit_value z).
  {
    intros l z.
    unfold parse_digits.
    assert (Haux : forall l acc,
      parse_digits_z_aux (l ++ z :: nil) acc =
      parse_digits_z_aux l acc * 10 + digit_value z).
    {
      intros l0.
      induction l0 as [| h t IH]; intros acc; simpl; [reflexivity |].
      rewrite IH. reflexivity.
    }
    apply Haux.
  }
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H16_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; reflexivity].
    + dump_pre_spatial.
      subst a.
      rewrite app_Znth1 by lia.
      rewrite (sublist_split 0 (i + 1) i lx) by lia.
      rewrite (sublist_single 0 i lx) by lia.
      rewrite Hparse_snoc.
      unfold digit_value.
      reflexivity.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_3 : p144_simplify_entail_wit_3.
Proof.
  pre_process.
  assert (H16_copy : fraction_parts lx sx ax bx) by exact H16.
  unfold fraction_parts in H16.
  destruct H16 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  assert (Hi_eq_sx : i = sx).
  {
    destruct (Z_lt_ge_dec i sx) as [Hlt | Hge]; [| lia].
    assert (Hdigit : digit_char (Znth i lx 0)) by (apply Hx_digit_pre; lia).
    unfold digit_char in Hdigit.
    rewrite app_Znth1 in H by lia.
    lia.
  }
  subst i.
  assert (Ha_eq : a = ax).
  {
    subst a.
    rewrite Hax_def.
    reflexivity.
  }
  subst a.
  split_pure_spatial.
  - rewrite Ha_eq. cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H16_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; reflexivity].
Qed. 

Lemma proof_of_p144_simplify_entail_wit_4 : p144_simplify_entail_wit_4.
Proof.
  pre_process.
  assert (H8_copy : fraction_parts lx sx ax bx) by exact H8.
  unfold fraction_parts in H8.
  destruct H8 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                  Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H8_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; subst b;
        assert (sublist (sx + 1) (sx + 1) lx = nil) as Hnil
          by (apply length_zero_iff_nil; rewrite sublist_length; lia);
        rewrite Hnil; reflexivity];
      try solve [dump_pre_spatial; subst; reflexivity];
      try solve [dump_pre_spatial; unfold parse_digits, parse_digits_z_aux, sublist; simpl; subst; reflexivity].
Qed. 

Lemma proof_of_p144_simplify_entail_wit_5 : p144_simplify_entail_wit_5.
Proof.
  pre_process.
  assert (H14_copy : fraction_parts lx sx ax bx) by exact H14.
  unfold fraction_parts in H14.
  destruct H14 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  assert (Hparse_snoc : forall l z,
    parse_digits (l ++ z :: nil) = parse_digits l * 10 + digit_value z).
  {
    intros l z.
    unfold parse_digits.
    assert (Haux : forall l0 acc,
      parse_digits_z_aux (l0 ++ z :: nil) acc =
      parse_digits_z_aux l0 acc * 10 + digit_value z).
    {
      intros l0.
      induction l0 as [| h t IH]; intros acc; simpl; [reflexivity |].
      rewrite IH. reflexivity.
    }
    apply Haux.
  }
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H14_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; reflexivity].
    + dump_pre_spatial.
      subst b.
      rewrite app_Znth1 by lia.
      rewrite (sublist_split (sx + 1) (i + 1) i lx) by lia.
      rewrite (sublist_single 0 i lx) by lia.
      rewrite Hparse_snoc.
      unfold digit_value.
      reflexivity.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_6 : p144_simplify_entail_wit_6.
Proof.
  pre_process.
  assert (H13_copy : fraction_parts lx sx ax bx) by exact H13.
  unfold fraction_parts in H13.
  destruct H13 as (Hsx_range & Hsx_char & Hx_digit_pre & Hx_digit_post &
                   Hax_def & Hbx_def & Hax_prefix & Hbx_suffix & Hax_pos & Hbx_pos).
  assert (Hi_eq : i = lenx) by lia.
  subst i.
  assert (Hb_eq : b = bx).
  {
    subst b.
    rewrite H8 in Hbx_def.
    symmetry; exact Hbx_def.
  }
  split_pure_spatial.
  - rewrite Hb_eq. cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H13_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; reflexivity].
Qed. 

Lemma proof_of_p144_simplify_entail_wit_7 : p144_simplify_entail_wit_7.
Proof.
  pre_process.
  subst retval.
  assert (H11_copy : fraction_parts ln sn cn dn) by exact H11.
  unfold fraction_parts in H11.
  destruct H11 as (Hsn_range & Hsn_char & Hn_digit_pre & Hn_digit_post &
                   Hcn_def & Hdn_def & Hcn_prefix & Hdn_suffix & Hcn_pos & Hdn_pos).
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H11_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; subst; reflexivity];
      try solve [dump_pre_spatial; unfold parse_digits, parse_digits_z_aux, sublist; simpl; subst; reflexivity].
Qed. 

Lemma proof_of_p144_simplify_entail_wit_8 : p144_simplify_entail_wit_8.
Proof.
  pre_process.
  assert (H15_copy : fraction_parts ln sn cn dn) by exact H15.
  unfold fraction_parts in H15.
  destruct H15 as (Hsn_range & Hsn_char & Hn_digit_pre & Hn_digit_post &
                   Hcn_def & Hdn_def & Hcn_prefix & Hdn_suffix & Hcn_pos & Hdn_pos).
  assert (Hi_lt_sn : i < sn).
  {
    destruct (Z.eq_dec i sn) as [-> | Hneq]; [| lia].
    rewrite app_Znth1 in H by lia.
    congruence.
  }
  assert (Hparse_snoc : forall l z,
    parse_digits (l ++ z :: nil) = parse_digits l * 10 + digit_value z).
  {
    intros l z.
    unfold parse_digits.
    assert (Haux : forall l0 acc,
      parse_digits_z_aux (l0 ++ z :: nil) acc =
      parse_digits_z_aux l0 acc * 10 + digit_value z).
    {
      intros l0.
      induction l0 as [| h t IH]; intros acc; simpl; [reflexivity |].
      rewrite IH. reflexivity.
    }
    apply Haux.
  }
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H15_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; reflexivity].
    + dump_pre_spatial.
      subst c.
      rewrite app_Znth1 by lia.
      rewrite (sublist_split 0 (i + 1) i ln) by lia.
      rewrite (sublist_single 0 i ln) by lia.
      rewrite Hparse_snoc.
      unfold digit_value.
      reflexivity.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_9 : p144_simplify_entail_wit_9.
Proof.
  pre_process.
  assert (H15_copy : fraction_parts ln sn cn dn) by exact H15.
  unfold fraction_parts in H15.
  destruct H15 as (Hsn_range & Hsn_char & Hn_digit_pre & Hn_digit_post &
                   Hcn_def & Hdn_def & Hcn_prefix & Hdn_suffix & Hcn_pos & Hdn_pos).
  assert (Hi_eq_sn : i = sn).
  {
    destruct (Z_lt_ge_dec i sn) as [Hlt | Hge]; [| lia].
    assert (Hdigit : digit_char (Znth i ln 0)) by (apply Hn_digit_pre; lia).
    unfold digit_char in Hdigit.
    rewrite app_Znth1 in H by lia.
    lia.
  }
  subst i.
  assert (Hc_eq : c = cn).
  {
    subst c.
    rewrite Hcn_def.
    reflexivity.
  }
  subst c.
  split_pure_spatial.
  - rewrite Hc_eq. cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H15_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; reflexivity].
Qed. 

Lemma proof_of_p144_simplify_entail_wit_10 : p144_simplify_entail_wit_10.
Proof.
  pre_process.
  assert (H7_copy : fraction_parts ln sn cn dn) by exact H7.
  unfold fraction_parts in H7.
  destruct H7 as (Hsn_range & Hsn_char & Hn_digit_pre & Hn_digit_post &
                  Hcn_def & Hdn_def & Hcn_prefix & Hdn_suffix & Hcn_pos & Hdn_pos).
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H7_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; subst; reflexivity];
      try solve [dump_pre_spatial; subst d;
        assert (sublist (sn + 1) (sn + 1) ln = nil) as Hnil
          by (apply length_zero_iff_nil; rewrite sublist_length; lia);
        rewrite Hnil; reflexivity].
Qed. 

Lemma proof_of_p144_simplify_entail_wit_11 : p144_simplify_entail_wit_11.
Proof.
  pre_process.
  assert (H13_copy : fraction_parts ln sn cn dn) by exact H13.
  unfold fraction_parts in H13.
  destruct H13 as (Hsn_range & Hsn_char & Hn_digit_pre & Hn_digit_post &
                   Hcn_def & Hdn_def & Hcn_prefix & Hdn_suffix & Hcn_pos & Hdn_pos).
  assert (Hparse_snoc : forall l z,
    parse_digits (l ++ z :: nil) = parse_digits l * 10 + digit_value z).
  {
    intros l z.
    unfold parse_digits.
    assert (Haux : forall l0 acc,
      parse_digits_z_aux (l0 ++ z :: nil) acc =
      parse_digits_z_aux l0 acc * 10 + digit_value z).
    {
      intros l0.
      induction l0 as [| h t IH]; intros acc; simpl; [reflexivity |].
      rewrite IH. reflexivity.
    }
    apply Haux.
  }
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H13_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; reflexivity].
    + dump_pre_spatial.
      subst d.
      rewrite app_Znth1 by lia.
      rewrite (sublist_split (sn + 1) (i + 1) i ln) by lia.
      rewrite (sublist_single 0 i ln) by lia.
      rewrite Hparse_snoc.
      unfold digit_value.
      reflexivity.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_12 : p144_simplify_entail_wit_12.
Proof.
  pre_process.
  assert (H12_copy : fraction_parts ln sn cn dn) by exact H12.
  unfold fraction_parts in H12.
  destruct H12 as (Hsn_range & Hsn_char & Hn_digit_pre & Hn_digit_post &
                   Hcn_def & Hdn_def & Hcn_prefix & Hdn_suffix & Hcn_pos & Hdn_pos).
  assert (Hi_eq : i = lenn) by lia.
  subst i.
  assert (Hd_eq : d = dn).
  {
    subst d.
    rewrite H9 in Hdn_def.
    symmetry; exact Hdn_def.
  }
  split_pure_spatial.
  - rewrite Hd_eq. cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H12_copy];
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; reflexivity].
Qed. 

Lemma proof_of_p144_simplify_entail_wit_13 : p144_simplify_entail_wit_13.
Proof.
  pre_process.
  assert (H5_copy : fraction_parts lx sx ax bx) by exact H5.
  assert (H6_copy : fraction_parts ln sn cn dn) by exact H6.
  assert (H7_copy : fraction_values_safe ax bx cn dn) by exact H7.
  unfold fraction_parts in H5, H6.
  destruct H5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hbx_pos).
  destruct H6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hdn_pos).
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; exact H5_copy];
      try solve [dump_pre_spatial; exact H6_copy];
      try solve [dump_pre_spatial; exact H7_copy];
      try solve [dump_pre_spatial; nia];
      try solve [dump_pre_spatial; reflexivity].
Qed. 

Lemma proof_of_p144_simplify_return_wit_1 : p144_simplify_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption].
    + dump_pre_spatial.
      unfold problem_144_spec.
      exists sx, sn, ax, bx, cn, dn.
      split; [exact H9 |].
      split; [exact H10 |].
      unfold bool_of.
      subst product_num product_den.
      symmetry.
      apply Z.eqb_neq.
      assumption.
Qed. 

Lemma proof_of_p144_simplify_return_wit_2 : p144_simplify_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption].
    + dump_pre_spatial.
      unfold problem_144_spec.
      exists sx, sn, ax, bx, cn, dn.
      split; [exact H9 |].
      split; [exact H10 |].
      unfold bool_of.
      subst product_num product_den.
      symmetry.
      apply Z.eqb_eq.
      assumption.
Qed. 
