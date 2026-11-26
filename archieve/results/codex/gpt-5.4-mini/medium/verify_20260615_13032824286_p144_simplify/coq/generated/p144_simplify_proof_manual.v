Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_13032824286_p144_simplify Require Import p144_simplify_goal.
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
  unfold fraction_parts in H10.
  unfold fraction_values_safe in H12.
  destruct H10 as [Hsx_rng [Hslash [Hdig_l [Hdig_r [Hax_eq [Hbx_eq [Hax_bound [Hbx_bound Hax_pos]]]]]]]].
  destruct H12 as [Hax_le [Hbx_le [Hcn_le Hdn_le]]].
  assert (Hi_lt_sx : i < sx).
  {
    destruct (Z.eq_dec i sx) as [-> | Hneq].
    - rewrite app_Znth1 in H3 by lia.
      rewrite Hslash in H3.
      congruence.
    - lia.
  }
  assert (Ha_bound : 0 <= a <= ax).
  {
    rewrite H4.
    apply Hax_bound.
    lia.
  }
  assert (Hdigit : 48 <= Znth i lx 0 <= 57).
  {
    specialize (Hdig_l i).
    assert (Hi_range : 0 <= i < sx) by lia.
    specialize (Hdig_l Hi_range).
    unfold digit_char in Hdig_l.
    lia.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Proof.
  pre_process.
  unfold fraction_parts in H10.
  unfold fraction_values_safe in H12.
  destruct H10 as [Hsx_rng [Hslash [Hdig_l [Hdig_r [Hax_eq [Hbx_eq [Hax_bound [Hbx_bound Hax_pos]]]]]]]].
  destruct H12 as [Hax_le [Hbx_le [Hcn_le Hdn_le]]].
  assert (Hi_lt_sx : i < sx).
  {
    destruct (Z.eq_dec i sx) as [-> | Hneq].
    - rewrite app_Znth1 in H3 by lia.
      rewrite Hslash in H3.
      congruence.
    - lia.
  }
  assert (Hi_lt_lx : i < Zlength lx) by lia.
  assert (Hdigit : 48 <= Znth i lx 0 <= 57).
  {
    specialize (Hdig_l i).
    assert (Hi_range : 0 <= i < sx) by lia.
    specialize (Hdig_l Hi_range).
    unfold digit_char in Hdig_l.
    lia.
  }
  assert (Ha_bound : 0 <= a <= ax).
  {
    rewrite H4.
    apply Hax_bound.
    lia.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_9 : p144_simplify_safety_wit_9.
Proof.
  pre_process.
  unfold fraction_parts in H9.
  unfold fraction_values_safe in H10.
  destruct H9 as [Hsx_rng [Hslash [Hdig_l [Hdig_r [Hax_eq [Hbx_eq [Hax_bound [Hbx_bound Hax_pos]]]]]]]].
  destruct H10 as [Hax_le [Hbx_le [Hcn_le Hdn_le]]].
  assert (Hi_lt_sx : i < sx).
  {
    destruct (Z.eq_dec i sx) as [-> | Hneq].
    - rewrite app_Znth1 in H2 by lia.
      rewrite Hslash in H2.
      congruence.
    - lia.
  }
  assert (Ha_bound : 0 <= a <= ax).
  { rewrite H3. apply Hax_bound. lia. }
  split_pures.
  - dump_pre_spatial.
    assert (Ha_max : a <= 46340).
    {
      eapply Z.le_trans.
      - exact (proj2 Ha_bound).
      - exact (proj2 Hax_le).
    }
    apply Z.le_trans with (m := 46340 * 10).
    + apply Z.mul_le_mono_nonneg_r; lia.
    + lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_16 : p144_simplify_safety_wit_16.
Proof.
  pre_process.
  unfold fraction_parts in H9.
  unfold fraction_values_safe in H11.
  destruct H9 as [Hsx_rng [Hslash [Hdig_l [Hdig_r [Hax_eq [Hbx_eq [Hax_bound [Hbx_bound Hax_pos]]]]]]]].
  destruct H11 as [Hax_le [Hbx_le [Hcn_le Hdn_le]]].
  prop_apply (CharArray.full_Zlength x_pre (lenx + 1) (lx ++ 0 :: nil)).
  Intros.
  assert (Hlenx : Zlength lx = lenx).
  {
    rewrite Zlength_app in H9.
    rewrite Zlength_cons in H9.
    rewrite Zlength_nil in H9.
    lia.
  }
  assert (Hi_gt_sx : sx < i) by lia.
  assert (Hdigit : 48 <= Znth i lx 0 <= 57).
  {
    specialize (Hdig_r i).
    assert (Hi_range : sx < i < Zlength lx) by lia.
    specialize (Hdig_r Hi_range).
    unfold digit_char in Hdig_r.
    lia.
  }
  assert (Hb_bound : 0 <= b <= bx).
  {
    rewrite H4.
    apply Hbx_bound.
    lia.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_17 : p144_simplify_safety_wit_17.
Proof.
  pre_process.
  unfold fraction_parts in H9.
  unfold fraction_values_safe in H11.
  destruct H9 as [Hsx_rng [Hslash [Hdig_l [Hdig_r [Hax_eq [Hbx_eq [Hax_bound [Hbx_bound Hax_pos]]]]]]]].
  destruct H11 as [Hax_le [Hbx_le [Hcn_le Hdn_le]]].
  prop_apply (CharArray.full_Zlength x_pre (lenx + 1) (lx ++ 0 :: nil)).
  Intros.
  assert (Hlenx : Zlength lx = lenx).
  {
    rewrite Zlength_app in H9.
    rewrite Zlength_cons in H9.
    rewrite Zlength_nil in H9.
    lia.
  }
  assert (Hi_gt_sx : sx < i) by lia.
  assert (Hdigit : 48 <= Znth i lx 0 <= 57).
  {
    specialize (Hdig_r i).
    assert (Hi_range : sx < i < Zlength lx) by lia.
    specialize (Hdig_r Hi_range).
    unfold digit_char in Hdig_r.
    lia.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_18 : p144_simplify_safety_wit_18.
Proof.
  pre_process.
  unfold fraction_parts in H9.
  unfold fraction_values_safe in H11.
  destruct H9 as [Hsx_rng [Hslash [Hdig_l [Hdig_r [Hax_eq [Hbx_eq [Hax_bound [Hbx_bound Hax_pos]]]]]]]].
  destruct H11 as [Hax_le [Hbx_le [Hcn_le Hdn_le]]].
  prop_apply (CharArray.full_Zlength x_pre (lenx + 1) (lx ++ 0 :: nil)).
  Intros.
  assert (Hlenx : Zlength lx = lenx).
  {
    rewrite Zlength_app in H9.
    rewrite Zlength_cons in H9.
    rewrite Zlength_nil in H9.
    lia.
  }
  assert (Hb_bound : 0 <= b <= bx).
  {
    rewrite H4.
    apply Hbx_bound.
    lia.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.
