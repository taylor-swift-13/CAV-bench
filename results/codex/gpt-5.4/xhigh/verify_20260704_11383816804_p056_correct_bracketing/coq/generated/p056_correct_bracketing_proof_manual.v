Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260704_11383816804_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p056_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (&( "n") # Int |-> len).
    cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold angle_level_upto. reflexivity.
    + unfold angle_nonnegative_prefix. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 : p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite app_Znth1 in H by (rewrite H3; lia).
    rewrite H10.
    unfold angle_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    unfold angle_delta.
    rewrite H.
    rewrite Z.eqb_refl.
    ring.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2 : p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite app_Znth1 in H by (rewrite H4; lia).
    rewrite H11.
    unfold angle_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    unfold angle_delta.
    rewrite H.
    change (Z.eqb 62 60) with false.
    change (Z.eqb 62 62) with true.
    ring.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3 : p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite app_Znth1 in H by (rewrite H4; lia).
    rewrite app_Znth1 in H0 by (rewrite H4; lia).
    rewrite H11.
    unfold angle_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    unfold angle_delta.
    apply Z.eqb_neq in H0.
    apply Z.eqb_neq in H.
    rewrite H0.
    rewrite H.
    ring.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_3 : p056_correct_bracketing_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold angle_nonnegative_prefix in *.
    intros k Hk.
    assert (Hcase : k < i \/ k = i) by lia.
    destruct Hcase as [Hlt | ->].
    + apply H10; lia.
    + rewrite <- H9. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1 : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  subst level.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      unfold problem_56_spec, bool_of, angle_balanced.
      rewrite Z.eqb_refl.
      assert (Hbal : angle_balanced l) by
        (split;
         [ replace (Zlength l) with len by lia; symmetry; exact H10
         | replace (Zlength l) with len by lia; exact H11 ]).
      tauto.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      unfold problem_56_spec, bool_of, angle_balanced.
      change (false = true <-> angle_balanced l).
      simpl.
      split.
      * intro Hfalse. discriminate Hfalse.
      * intro Hbal.
        destruct Hbal as [Hbal _].
        exfalso.
        apply H.
        replace (Zlength l) with len in Hbal by lia.
        rewrite H10.
        exact Hbal.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 : p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_56_spec, bool_of, angle_balanced.
      change (false = true <-> angle_balanced l).
      simpl.
      split.
      * intro Hfalse. discriminate Hfalse.
      * intro Hbal.
        destruct Hbal as [_ Hbal].
        unfold angle_nonnegative_prefix in Hbal.
        specialize (Hbal i).
        assert (Hrange : 0 <= i < Zlength l) by (rewrite H2; lia).
        specialize (Hbal Hrange).
        exfalso.
        rewrite <- H9 in Hbal.
        lia.
Qed.
