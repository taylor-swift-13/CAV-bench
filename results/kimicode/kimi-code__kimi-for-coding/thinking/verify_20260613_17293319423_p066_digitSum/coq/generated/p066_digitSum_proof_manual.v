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
From SimpleC.EE.CAV.verify_20260613_17293319423_p066_digitSum Require Import p066_digitSum_goal.
From SimpleC.EE.CAV.verify_20260613_17293319423_p066_digitSum Require Import p066_digitSum_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p066_digitSum.
Local Open Scope sac.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite (Znth_app_l_zero l i) by (rewrite H4; lia).
    rewrite H5.
    assert (Hi : i < Zlength l) by (rewrite H4; lia).
    pose proof (H7 i H2 Hi) as Hrange.
    lia.
  - dump_pre_spatial.
    rewrite (Znth_app_l_zero l i) by (rewrite H4; lia).
    rewrite H5.
    assert (Hi : i < Zlength l) by (rewrite H4; lia).
    pose proof (H7 i H2 Hi) as Hrange.
    lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    rewrite H.
    apply derivable1_refl.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. rewrite sum_upper_upto_0. reflexivity.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H0.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      rewrite (Znth_app_l_zero l i) in H by (rewrite H4; lia).
      rewrite (Znth_app_l_zero l i) in H0 by (rewrite H4; lia).
      rewrite (Znth_app_l_zero l i) by (rewrite H4; lia).
      rewrite H5.
      rewrite (sum_upper_upto_S_upper l i).
      * reflexivity.
      * rewrite H4; lia.
      * apply is_upper_true. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      rewrite (Znth_app_l_zero l i) in H by (rewrite H3; lia).
      rewrite H4.
      rewrite (sum_upper_upto_S_not_upper l i).
      * reflexivity.
      * rewrite H3; lia.
      * apply is_upper_false_lt. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      rewrite (Znth_app_l_zero l i) in H by (rewrite H4; lia).
      rewrite H5.
      rewrite (sum_upper_upto_S_not_upper l i).
      * reflexivity.
      * rewrite H4; lia.
      * apply is_upper_false_gt. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      rewrite Hi in H3.
      rewrite <- H2 in H3.
      rewrite sum_upper_upto_full in H3.
      unfold problem_66_spec.
      exact H3.
Qed.
