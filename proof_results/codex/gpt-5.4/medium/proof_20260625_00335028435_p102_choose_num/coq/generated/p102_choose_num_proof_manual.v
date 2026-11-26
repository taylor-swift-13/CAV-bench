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
From SimpleC.EE.CAV.proof_20260625_00335028435_p102_choose_num Require Import p102_choose_num_goal.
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
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_102_spec, problem_102_pre in *.
    split; intros Hexists.
    + assert (Heven : Z.even y_pre = true).
      {
        destruct (Z.even y_pre) eqn:Hy_even; auto.
        assert (Hmod1 : y_pre % 2 = 1).
        {
          rewrite Z.rem_mod_nonneg by lia.
          rewrite Zmod_even, Hy_even.
          reflexivity.
        }
        exfalso; apply H; exact Hmod1.
      }
      repeat split.
      * exact Heven.
      * lia.
      * lia.
      * intros z' Hz'.
        lia.
    + exfalso.
      apply Hexists.
      exists y_pre.
      repeat split; try lia.
      assert (Heven : Z.even y_pre = true).
      {
        destruct (Z.even y_pre) eqn:Hy_even; auto.
        assert (Hmod1 : y_pre % 2 = 1).
        {
          rewrite Z.rem_mod_nonneg by lia.
          rewrite Zmod_even, Hy_even.
          reflexivity.
        }
        exfalso; apply H; exact Hmod1.
      }
      exact Heven.
Qed.

Lemma proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_102_spec, problem_102_pre in *.
    split; intros Hexists.
    + assert (Heven : Z.even y_pre = true).
      {
        destruct (Z.even y_pre) eqn:Hy_even; auto.
        assert (Hmod1 : y_pre % 2 = 1).
        {
          rewrite Z.rem_mod_nonneg by lia.
          rewrite Zmod_even, Hy_even.
          reflexivity.
        }
        exfalso; apply H; exact Hmod1.
      }
      repeat split.
      * exact Heven.
      * lia.
      * lia.
      * intros z' Hz'.
        lia.
    + exfalso.
      apply Hexists.
      exists y_pre.
      repeat split; try lia.
      assert (Heven : Z.even y_pre = true).
      {
        destruct (Z.even y_pre) eqn:Hy_even; auto.
        assert (Hmod1 : y_pre % 2 = 1).
        {
          rewrite Z.rem_mod_nonneg by lia.
          rewrite Zmod_even, Hy_even.
          reflexivity.
        }
        exfalso; apply H; exact Hmod1.
      }
      exact Heven.
Qed.

Lemma proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_102_spec, problem_102_pre in *.
    assert (Hgt : x_pre < y_pre) by lia.
    assert (Hy_odd : Z.odd y_pre = true).
    {
      destruct (Z.odd y_pre) eqn:Hy_odd; simpl in H.
      - reflexivity.
      - assert (Hmod0 : y_pre % 2 = 0).
        {
          rewrite Z.rem_mod_nonneg by lia.
          rewrite Zmod_odd, Hy_odd.
          reflexivity.
        }
        rewrite Hmod0 in H. discriminate.
    }
    split; intros Hexists.
    + assert (Heven_prev : Z.even (y_pre - 1) = true).
      {
        pose proof Hy_odd as Hy_odd_wit.
        apply Z.odd_spec in Hy_odd_wit.
        destruct Hy_odd_wit as [k Hk].
        subst y_pre.
        replace (2 * k + 1 - 1) with (2 * k) by lia.
        apply Z.even_even.
      }
      repeat split.
      * exact Heven_prev.
      * lia.
      * lia.
      * intros z' Hz'.
        assert (Hz_eq : z' = y_pre) by lia.
        subst z'.
        assert (Hy_not_even : Z.even y_pre <> true).
        {
          intro Hy_even.
          rewrite Zodd_even_bool in Hy_odd.
          rewrite Hy_even in Hy_odd.
          discriminate.
        }
        destruct (Z.even y_pre) eqn:Hy_even.
        -- exfalso; apply Hy_not_even; reflexivity.
        -- reflexivity.
    + exfalso.
      apply Hexists.
      exists (y_pre - 1).
      repeat split; try lia.
      assert (Heven_prev : Z.even (y_pre - 1) = true).
      {
        pose proof Hy_odd as Hy_odd_wit.
        apply Z.odd_spec in Hy_odd_wit.
        destruct Hy_odd_wit as [k Hk].
        subst y_pre.
        replace (2 * k + 1 - 1) with (2 * k) by lia.
        apply Z.even_even.
      }
      exact Heven_prev.
Qed.

Lemma proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_102_spec, problem_102_pre in *.
    split; intros Hexists.
    {
      destruct Hexists as [z [Hz1 [Hz2 Hz_even]]].
      assert (Hz : z = y_pre) by lia.
      subst z.
      assert (Hy_odd : Z.odd y_pre = true).
      {
        destruct (Z.odd y_pre) eqn:Hy_odd; simpl in H.
        - reflexivity.
        - assert (Hmod0 : y_pre % 2 = 0).
          {
            rewrite Z.rem_mod_nonneg by lia.
            rewrite Zmod_odd, Hy_odd.
            reflexivity.
          }
          rewrite Hmod0 in H. discriminate.
      }
      assert (Hy_not_even : Z.even y_pre <> true).
      {
        intro Hy_even.
        rewrite Zodd_even_bool in Hy_odd.
        rewrite Hy_even in Hy_odd.
        discriminate.
      }
      exfalso.
      apply Hy_not_even.
      exact Hz_even.
    }
    + reflexivity.
Qed.

Lemma proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_102_spec, problem_102_pre in *.
    split; intros Hexists.
    + destruct Hexists as [z [Hz1 [Hz2 _]]].
      lia.
    + reflexivity.
Qed.
