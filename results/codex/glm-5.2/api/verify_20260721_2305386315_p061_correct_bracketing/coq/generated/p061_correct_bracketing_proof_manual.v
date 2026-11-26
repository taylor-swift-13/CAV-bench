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
From SimpleC.EE.CAV.verify_20260721_2305386315_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
Require Import SimpleC.EE.CAV.verify_20260721_2305386315_p061_correct_bracketing.p061_correct_bracketing_lib.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_safety_wit_4 : p061_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hb : paren_level_upto i l <= i).
    { apply paren_level_upto_upper_bound. lia. }
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold paren_nonnegative_prefix. intros k [Hklo Hkhi]. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (HZ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply Znth_app_cons0. split; lia. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite paren_level_upto_step by lia.
      assert (Hd : paren_delta (Znth i l 0) = 0).
      { apply paren_delta_neq.
        - rewrite <- HZ. assumption.
        - rewrite <- HZ. assumption. }
      rewrite Hd. lia.
    + dump_pre_spatial.
      apply paren_nonnegative_prefix_step.
      * assumption.
      * rewrite paren_level_upto_step by lia.
        assert (Hd : paren_delta (Znth i l 0) = 0).
        { apply paren_delta_neq.
          - rewrite <- HZ. assumption.
          - rewrite <- HZ. assumption. }
        rewrite Hd. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (HZ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply Znth_app_cons0. split; lia. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_step by lia.
      assert (Hv : Znth i l 0 = 41).
      { rewrite <- HZ. assumption. }
      rewrite Hv. rewrite paren_delta_41. lia.
    + dump_pre_spatial.
      apply paren_nonnegative_prefix_step.
      * assumption.
      * rewrite paren_level_upto_step by lia.
        assert (Hv : Znth i l 0 = 41).
        { rewrite <- HZ. assumption. }
        rewrite Hv. rewrite paren_delta_41. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (HZ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply Znth_app_cons0. split; lia. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_step by lia.
      assert (Hv : Znth i l 0 = 40).
      { rewrite <- HZ. assumption. }
      rewrite Hv. rewrite paren_delta_40. lia.
    + dump_pre_spatial.
      apply paren_nonnegative_prefix_step.
      * assumption.
      * rewrite paren_level_upto_step by lia.
        assert (Hv : Znth i l 0 = 40).
        { rewrite <- HZ. assumption. }
        rewrite Hv. rewrite paren_delta_40. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      apply problem_61_spec_1.
      unfold paren_balanced.
      split.
      * assert (Hi : i = Zlength l) by lia.
        rewrite <- Hi. lia.
      * assert (Hi : i = Zlength l) by lia.
        rewrite <- Hi. assumption.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      apply problem_61_spec_0.
      intro Hbal.
      unfold paren_balanced in Hbal.
      destruct Hbal as [Hbal1 Hbal2].
      assert (Hi : i = Zlength l) by lia.
      rewrite <- Hi in Hbal1.
      lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (HZ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply Znth_app_cons0. split; lia. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      apply problem_61_spec_0.
      intro Hbal.
      unfold paren_balanced in Hbal.
      destruct Hbal as [Hbal1 Hbal2].
      assert (Hstep : paren_level_upto (i + 1) l = level - 1).
      { rewrite paren_level_upto_step by lia.
        assert (Hv : Znth i l 0 = 41).
        { rewrite <- HZ. assumption. }
        rewrite Hv. rewrite paren_delta_41. lia. }
      apply (paren_nonnegative_prefix_fail i l).
      * lia.
      * lia.
      * rewrite Hstep. lia.
      * exact Hbal2.
Qed.
