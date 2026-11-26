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
From SimpleC.EE.CAV.verify_20260720_00504229600_p102_choose_num Require Import p102_choose_num_goal.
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
    unfold problem_102_spec, problem_102_pre.
    split.
    + intros Hexists.
      destruct Hexists as [z [Hz1 [Hz2 HzEven]]].
      assert (Hyx : y_pre = x_pre) by lia.
      replace x_pre with y_pre in Hz1 by exact Hyx.
      assert (z = y_pre) by (lia).
      subst z.
      split; [ exact HzEven |].
      split; [ lia |].
      split; [ lia |].
      intros z' [Hz_lt Hz_le].
      lia.
    + intros Hnone.
      exfalso.
      apply Hnone.
      exists y_pre.
      split.
      * lia.
      * split.
        { lia. }
        { assert (Hy_mod : y_pre mod 2 = 0).
          {
            assert (Hrange : 0 <= y_pre mod 2 < 2) by (apply Z.mod_pos_bound; lia).
            assert (HyRem : y_pre % 2 = y_pre mod 2) by (apply Z.rem_mod_nonneg; lia).
            destruct (Z.eq_dec (y_pre % 2) 0) as [Hy0 | Hy0].
            - rewrite HyRem in Hy0.
              exact Hy0.
            - exfalso.
              rewrite HyRem in Hy0.
              assert (Hy1 : y_pre mod 2 = 1) by lia.
              rewrite <- HyRem in Hy1.
              apply H0.
              exact Hy1.
          }
          rewrite Zeven_mod; rewrite Hy_mod; reflexivity. }
Qed.

Lemma proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_102_spec, problem_102_pre.
    split.
    + intros Hexists.
      destruct Hexists as [z [Hz1 [Hz2 HzEven]]].
      assert (Hyx : y_pre = x_pre) by lia.
      replace x_pre with y_pre in Hz1 by exact Hyx.
      assert (z = y_pre) by lia.
      subst z.
      split; [ exact HzEven |].
      split; [ lia |].
      split; [ lia |].
      intros z' [Hz1 Hz2].
      lia.
    + intros Hnone.
      exfalso.
      apply Hnone.
      exists y_pre.
      split.
      * assert (Hy_mod : y_pre mod 2 = 0).
        {
          assert (Hrange : 0 <= y_pre mod 2 < 2) by (apply Z.mod_pos_bound; lia).
          assert (HyRem : y_pre % 2 = y_pre mod 2) by (apply Z.rem_mod_nonneg; lia).
          destruct (Z.eq_dec (y_pre % 2) 0) as [Hy_mod | Hy_mod].
          - rewrite HyRem in Hy_mod.
            exact Hy_mod.
          - exfalso.
            rewrite HyRem in Hy_mod.
            assert (Hy1 : y_pre mod 2 = 1) by lia.
            rewrite <- HyRem in Hy1.
            apply H0.
            exact Hy1.
        }
        rewrite Zeven_mod; rewrite Hy_mod; reflexivity.
      * split; [ lia |].
        split; [ lia |].
        intros z' [Hz1 Hz2].
        lia.
Qed.

Lemma proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_102_spec, problem_102_pre.
    split.
    + intros Hexists.
      split.
      * assert (Hodd : y_pre mod 2 = 1) by lia.
        rewrite Z.even_spec.
        exists (y_pre / 2).
        assert (Hy_div : y_pre = 2 * (y_pre / 2) + 1) by
          (rewrite (Z.div_mod y_pre 2) by lia; rewrite Hodd; lia).
        lia.
      * split; [ lia |].
        split; [ lia |].
        intros z' [Hz_lt Hz_le].
        assert (z' = y_pre) by lia.
        subst z'.
        assert (Hodd : y_pre mod 2 = 1) by lia.
        rewrite Zeven_mod; rewrite Hodd; reflexivity.
    + intros Hnone.
      exfalso.
      apply Hnone.
      exists (y_pre - 1).
      split.
      * assert (Hodd : y_pre mod 2 = 1) by lia.
        rewrite Z.even_spec.
        exists (y_pre / 2).
        assert (Hy_div : y_pre = 2 * (y_pre / 2) + 1) by
          (rewrite (Z.div_mod y_pre 2) by lia; rewrite Hodd; lia).
        lia.
      * split; [ lia |].
        split; [ lia |].
        intros z' [Hz_lt Hz_le].
        lia.
Qed.

Lemma proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_102_spec, problem_102_pre.
    split.
    + intros Hexists.
      exfalso.
      destruct Hexists as [z [Hz1 [Hz2 HzEven]]].
      assert (z = y_pre) by lia.
      subst z.
      assert (Hodd : y_pre mod 2 = 1) by lia.
      rewrite Zeven_mod in HzEven.
      rewrite Hodd in HzEven.
      discriminate.
    + intros _.
      reflexivity.
Qed.

Lemma proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_102_spec, problem_102_pre.
    split.
    + intros Hexists.
      exfalso.
      destruct Hexists as [z [Hz1 Hz2]].
      lia.
    + intros _.
      reflexivity.
Qed.
