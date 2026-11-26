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
From SimpleC.EE.CAV.verify_20260613_12364925409_p102_choose_num Require Import p102_choose_num_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p102_choose_num.
Local Open Scope sac.

Lemma proof_of_p102_choose_num_return_wit_1 : p102_choose_num_return_wit_1.
Proof.
  intros y_pre x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hmod1.
    Intros_p Hmod2.
    Intros_p Heq.
    Intros_p Hge.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    cancel.
  - Intros_p Hmod1.
    Intros_p Hmod2.
    Intros_p Heq.
    Intros_p Hge.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    dump_pre_spatial.
    subst x_pre.
    assert (Heven_y : Z.even y_pre = true).
    {
      destruct (Z.Even_or_Odd y_pre) as [Hev | Hodd].
      - apply (proj2 (Z.even_spec y_pre)).
        exact Hev.
      - exfalso.
        unfold Z.Odd in Hodd.
        destruct Hodd as [k Hk].
        apply Hmod2.
        assert (Hmodk : Z.rem (2 * k + 1) 2 = 1).
        {
          rewrite Z.rem_mod_nonneg by lia.
          replace (2 * k + 1) with (1 + k * 2) by lia.
          rewrite (Z.mod_add 1 k 2) by lia.
          rewrite Z.mod_small by lia.
          reflexivity.
        }
        rewrite Hk.
        exact Hmodk.
    }
    unfold problem_102_spec.
    split.
    + intros _.
      split.
      * exact Heven_y.
      * split; [lia |].
        split; [lia |].
        intros z' [Hz1 Hz2].
        lia.
    + intros Hno.
      exfalso.
      apply Hno.
      exists y_pre.
      split; [lia |].
      split; [lia |].
      exact Heven_y.
Qed.

Lemma proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Proof.
  intros y_pre x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hmod.
    Intros_p Hneq.
    Intros_p Hge.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    cancel.
  - Intros_p Hmod.
    Intros_p Hneq.
    Intros_p Hge.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    dump_pre_spatial.
    assert (Heven_y : Z.even y_pre = true).
    {
      destruct (Z.Even_or_Odd y_pre) as [Hev | Hodd].
      - apply (proj2 (Z.even_spec y_pre)).
        exact Hev.
      - exfalso.
        unfold Z.Odd in Hodd.
        destruct Hodd as [k Hk].
        apply Hmod.
        assert (Hmodk : Z.rem (2 * k + 1) 2 = 1).
        {
          rewrite Z.rem_mod_nonneg by lia.
          replace (2 * k + 1) with (1 + k * 2) by lia.
          rewrite (Z.mod_add 1 k 2) by lia.
          rewrite Z.mod_small by lia.
          reflexivity.
        }
        rewrite Hk.
        exact Hmodk.
    }
    unfold problem_102_spec.
    split.
    + intros _.
      split.
      * exact Heven_y.
      * split; [lia |].
        split; [lia |].
        intros z' [Hz1 Hz2].
        lia.
    + intros Hno.
      exfalso.
      apply Hno.
      exists y_pre.
      split; [lia |].
      split; [lia |].
      exact Heven_y.
Qed.

Lemma proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Proof.
  intros y_pre x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hmod.
    Intros_p Hneq.
    Intros_p Hge.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    cancel.
  - Intros_p Hmod.
    Intros_p Hneq.
    Intros_p Hge.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    dump_pre_spatial.
    assert (Hynonneg : 0 <= y_pre) by lia.
    pose proof (Z.rem_mod_nonneg y_pre 2) as Hremmod.
    specialize (Hremmod Hynonneg ltac:(lia)).
    rewrite Hremmod in Hmod.
    assert (Hydecomp : y_pre = 2 * (y_pre / 2) + 1).
    {
      pose proof (Z.div_mod y_pre 2 ltac:(lia)) as Hdiv.
      lia.
    }
    unfold problem_102_spec.
    split.
    + intros _.
      split.
      * replace (y_pre - 1) with (2 * (y_pre / 2)) by lia.
        apply Z.even_even.
      * split; [lia |].
        split; [lia |].
        intros z' [Hz1 Hz2].
        assert (z' = y_pre) by lia.
        subst z'.
        rewrite Hydecomp.
        apply Z.even_odd.
    + intros Hno.
      exfalso.
      apply Hno.
      exists (2 * (y_pre / 2)).
      split; [lia |].
      split; [lia |].
      apply Z.even_even.
Qed.

Lemma proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Proof.
  intros y_pre x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hmod.
    Intros_p Heq.
    Intros_p Hge.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    cancel.
  - Intros_p Hmod.
    Intros_p Heq.
    Intros_p Hge.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    dump_pre_spatial.
    assert (Hynonneg : 0 <= y_pre) by lia.
    pose proof (Z.rem_mod_nonneg y_pre 2) as Hremmod.
    specialize (Hremmod Hynonneg ltac:(lia)).
    rewrite Hremmod in Hmod.
    assert (Hydecomp : y_pre = 2 * (y_pre / 2) + 1).
    {
      pose proof (Z.div_mod y_pre 2 ltac:(lia)) as Hdiv.
      lia.
    }
    subst x_pre.
    unfold problem_102_spec.
    split.
    + intros Hex.
      exfalso.
      destruct Hex as [z [Hz1 [Hz2 Hevz]]].
      assert (z = y_pre) by lia.
      subst z.
      rewrite Hydecomp in Hevz.
      rewrite Z.even_odd in Hevz.
      discriminate.
    + intros _.
      reflexivity.
Qed.

Lemma proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.
Proof.
  intros y_pre x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    cancel.
  - Intros_p Hlt.
    Intros_p Hpre.
    Intros_p Hx1.
    Intros_p Hxmax.
    Intros_p Hy1.
    Intros_p Hymax.
    dump_pre_spatial.
    unfold problem_102_spec.
    split.
    + intros Hex.
      exfalso.
      destruct Hex as [z [Hz1 [Hz2 Hevz]]].
      lia.
    + intros _.
      reflexivity.
Qed.
