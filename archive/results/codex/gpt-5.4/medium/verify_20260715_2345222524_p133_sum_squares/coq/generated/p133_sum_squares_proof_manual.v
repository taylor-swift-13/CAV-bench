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
From SimpleC.EE.CAV.verify_20260715_2345222524_p133_sum_squares Require Import p133_sum_squares_goal.
From SimpleC.EE.CAV.verify_20260715_2345222524_p133_sum_squares Require Import p133_sum_squares_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p133_sum_squares.
Local Open Scope sac.

Lemma proof_of_sum_squares_safety_wit_3_split_goal_1 : sum_squares_safety_wit_3_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre0].
  specialize (Hpre0 i ltac:(lia)).
  cbn in Hpre0.
  destruct Hpre0 as [Hd _].
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_3_split_goal_2 : sum_squares_safety_wit_3_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre0].
  specialize (Hpre0 i ltac:(lia)).
  cbn in Hpre0.
  destruct Hpre0 as [Hd _].
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_3 : sum_squares_safety_wit_3.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre0].
    specialize (Hpre0 i ltac:(lia)).
    cbn in Hpre0.
    destruct Hpre0 as [Hd _].
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre0].
    specialize (Hpre0 i ltac:(lia)).
    cbn in Hpre0.
    destruct Hpre0 as [Hd _].
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_4_split_goal_1 : sum_squares_safety_wit_4_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre0].
  specialize (Hpre0 i ltac:(lia)).
  cbn in Hpre0.
  destruct Hpre0 as [Hd _].
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_4_split_goal_2 : sum_squares_safety_wit_4_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre0].
  specialize (Hpre0 i ltac:(lia)).
  cbn in Hpre0.
  destruct Hpre0 as [Hd _].
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre0].
    specialize (Hpre0 i ltac:(lia)).
    cbn in Hpre0.
    destruct Hpre0 as [Hd _].
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre0].
    specialize (Hpre0 i ltac:(lia)).
    cbn in Hpre0.
    destruct Hpre0 as [Hd _].
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_6_split_goal_1 : sum_squares_safety_wit_6_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre0].
  specialize (Hpre0 i ltac:(lia)).
  destruct Hpre0 as [_ [Hq [_ _]]].
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_6_split_goal_2 : sum_squares_safety_wit_6_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre0].
  specialize (Hpre0 i ltac:(lia)).
  destruct Hpre0 as [_ [_ [Hz _]]].
  unfold ceil_ratio_133 in Hz.
  replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hz
    by (symmetry; apply Z.ltb_lt; lia).
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hpre0].
    specialize (Hpre0 i ltac:(lia)).
    cbn in Hpre0.
    destruct Hpre0 as [_ [Hq [_ _]]].
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hpre0].
    specialize (Hpre0 i ltac:(lia)).
    cbn in Hpre0.
    destruct Hpre0 as [_ [_ [Hz _]]].
    unfold ceil_ratio_133 in Hz.
    replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hz
      by (symmetry; apply Z.ltb_lt; lia).
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8_split_goal_1 : sum_squares_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i ltac:(lia)).
  destruct Hpre as [_ [_ [_ Hstep]]].
  unfold problem_133_prefix_z in PreH10.
  subst sum.
  change (sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)) in Hstep.
  change (sum_squares_ratio_133 (sublist 0 i nums) (sublist 0 i dens)) in PreH10.
  unfold sum_squares_ratio_133 in Hstep at 2.
  rewrite (sublist_split 0 (i + 1) i nums) in Hstep by lia.
  rewrite (sublist_split 0 (i + 1) i dens) in Hstep by lia.
  rewrite (sublist_single 0 i nums) in Hstep by lia.
  rewrite (sublist_single 0 i dens) in Hstep by lia.
  unfold ceil_ratio_133 in Hstep.
  replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hstep
    by (symmetry; apply Z.ltb_lt; lia).
  simpl in Hstep.
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8_split_goal_2 : sum_squares_safety_wit_8_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i ltac:(lia)).
  destruct Hpre as [_ [_ [_ Hstep]]].
  unfold problem_133_prefix_z in PreH10.
  subst sum.
  change (sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)) in Hstep.
  change (sum_squares_ratio_133 (sublist 0 i nums) (sublist 0 i dens)) in PreH10.
  unfold sum_squares_ratio_133 in Hstep at 2.
  rewrite (sublist_split 0 (i + 1) i nums) in Hstep by lia.
  rewrite (sublist_split 0 (i + 1) i dens) in Hstep by lia.
  rewrite (sublist_single 0 i nums) in Hstep by lia.
  rewrite (sublist_single 0 i dens) in Hstep by lia.
  unfold ceil_ratio_133 in Hstep.
  replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hstep
    by (symmetry; apply Z.ltb_lt; lia).
  simpl in Hstep.
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hpre].
    specialize (Hpre i ltac:(lia)).
    cbn in Hpre.
    destruct Hpre as [_ [_ [_ Hstep]]].
    unfold problem_133_prefix_z in PreH10.
    subst sum.
    change (sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)) in Hstep.
    change (sum_squares_ratio_133 (sublist 0 i nums) (sublist 0 i dens)) in PreH10.
    unfold sum_squares_ratio_133 in Hstep at 2.
    rewrite (sublist_split 0 (i + 1) i nums) in Hstep by lia.
    rewrite (sublist_split 0 (i + 1) i dens) in Hstep by lia.
    rewrite (sublist_single 0 i nums) in Hstep by lia.
    rewrite (sublist_single 0 i dens) in Hstep by lia.
    unfold ceil_ratio_133 in Hstep.
    replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hstep
      by (symmetry; apply Z.ltb_lt; lia).
    simpl in Hstep.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hpre].
    specialize (Hpre i ltac:(lia)).
    cbn in Hpre.
    destruct Hpre as [_ [_ [_ Hstep]]].
    unfold problem_133_prefix_z in PreH10.
    subst sum.
    change (sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)) in Hstep.
    change (sum_squares_ratio_133 (sublist 0 i nums) (sublist 0 i dens)) in PreH10.
    unfold sum_squares_ratio_133 in Hstep at 2.
    rewrite (sublist_split 0 (i + 1) i nums) in Hstep by lia.
    rewrite (sublist_split 0 (i + 1) i dens) in Hstep by lia.
    rewrite (sublist_single 0 i nums) in Hstep by lia.
    rewrite (sublist_single 0 i dens) in Hstep by lia.
    unfold ceil_ratio_133 in Hstep.
    replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hstep
      by (symmetry; apply Z.ltb_lt; lia).
    simpl in Hstep.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9_split_goal_1 : sum_squares_safety_wit_9_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i ltac:(lia)).
  destruct Hpre as [_ [_ [Hz _]]].
  unfold ceil_ratio_133 in Hz.
  replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hz
    by (symmetry; apply Z.ltb_lt; lia).
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9_split_goal_2 : sum_squares_safety_wit_9_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i ltac:(lia)).
  destruct Hpre as [_ [_ [Hz _]]].
  unfold ceil_ratio_133 in Hz.
  replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hz
    by (symmetry; apply Z.ltb_lt; lia).
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hpre].
    specialize (Hpre i ltac:(lia)).
    cbn in Hpre.
    destruct Hpre as [_ [_ [Hz _]]].
    unfold ceil_ratio_133 in Hz.
    replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hz
      by (symmetry; apply Z.ltb_lt; lia).
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hpre].
    specialize (Hpre i ltac:(lia)).
    cbn in Hpre.
    destruct Hpre as [_ [_ [Hz _]]].
    unfold ceil_ratio_133 in Hz.
    replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hz
      by (symmetry; apply Z.ltb_lt; lia).
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10_split_goal_1 : sum_squares_safety_wit_10_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i ltac:(lia)).
  destruct Hpre as [_ [_ [_ Hstep]]].
  unfold problem_133_prefix_z in PreH10.
  subst sum.
  unfold sum_squares_ratio_133 in Hstep at 2.
  rewrite (sublist_split 0 (i + 1) i nums) in Hstep by lia.
  rewrite (sublist_split 0 (i + 1) i dens) in Hstep by lia.
  rewrite (sublist_single 0 i nums) in Hstep by lia.
  rewrite (sublist_single 0 i dens) in Hstep by lia.
  unfold ceil_ratio_133 in Hstep.
  assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = false) by (apply Z.ltb_ge; change (((Znth i nums 0) % (Znth i dens 0)) <= 0); exact PreH1).
  rewrite H in Hstep.
  simpl in Hstep.
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10_split_goal_2 : sum_squares_safety_wit_10_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i ltac:(lia)).
  destruct Hpre as [_ [_ [_ Hstep]]].
  unfold problem_133_prefix_z in PreH10.
  subst sum.
  unfold sum_squares_ratio_133 in Hstep at 2.
  rewrite (sublist_split 0 (i + 1) i nums) in Hstep by lia.
  rewrite (sublist_split 0 (i + 1) i dens) in Hstep by lia.
  rewrite (sublist_single 0 i nums) in Hstep by lia.
  rewrite (sublist_single 0 i dens) in Hstep by lia.
  unfold ceil_ratio_133 in Hstep.
  assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = false) by (apply Z.ltb_ge; change (((Znth i nums 0) % (Znth i dens 0)) <= 0); exact PreH1).
  rewrite H in Hstep.
  simpl in Hstep.
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10 : sum_squares_safety_wit_10.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hpre].
    specialize (Hpre i ltac:(lia)).
    cbn in Hpre.
    destruct Hpre as [_ [_ [_ Hstep]]].
    unfold problem_133_prefix_z in PreH10.
    subst sum.
    unfold sum_squares_ratio_133 in Hstep at 2.
    rewrite (sublist_split 0 (i + 1) i nums) in Hstep by lia.
    rewrite (sublist_split 0 (i + 1) i dens) in Hstep by lia.
    rewrite (sublist_single 0 i nums) in Hstep by lia.
    rewrite (sublist_single 0 i dens) in Hstep by lia.
    unfold ceil_ratio_133 in Hstep.
    assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = false) by (apply Z.ltb_ge; change (((Znth i nums 0) % (Znth i dens 0)) <= 0); exact PreH1).
    rewrite H in Hstep.
    simpl in Hstep.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hpre].
    specialize (Hpre i ltac:(lia)).
    cbn in Hpre.
    destruct Hpre as [_ [_ [_ Hstep]]].
    unfold problem_133_prefix_z in PreH10.
    subst sum.
    unfold sum_squares_ratio_133 in Hstep at 2.
    rewrite (sublist_split 0 (i + 1) i nums) in Hstep by lia.
    rewrite (sublist_split 0 (i + 1) i dens) in Hstep by lia.
    rewrite (sublist_single 0 i nums) in Hstep by lia.
    rewrite (sublist_single 0 i dens) in Hstep by lia.
    unfold ceil_ratio_133 in Hstep.
    assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = false) by (apply Z.ltb_ge; change (((Znth i nums 0) % (Znth i dens 0)) <= 0); exact PreH1).
    rewrite H in Hstep.
    simpl in Hstep.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11_split_goal_1 : sum_squares_safety_wit_11_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre].
  specialize (Hpre i ltac:(lia)).
  destruct Hpre as [_ [_ [Hz _]]].
  unfold ceil_ratio_133 in Hz.
  assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = false) by (apply Z.ltb_ge; change (((Znth i nums 0) % (Znth i dens 0)) <= 0); exact PreH1).
  rewrite H in Hz.
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11_split_goal_2 : sum_squares_safety_wit_11_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre].
  specialize (Hpre i ltac:(lia)).
  destruct Hpre as [_ [_ [Hz _]]].
  unfold ceil_ratio_133 in Hz.
  assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = false) by (apply Z.ltb_ge; change (((Znth i nums 0) % (Znth i dens 0)) <= 0); exact PreH1).
  rewrite H in Hz.
  lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11 : sum_squares_safety_wit_11.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre].
    specialize (Hpre i ltac:(lia)).
    cbn in Hpre.
    destruct Hpre as [_ [_ [Hz _]]].
    unfold ceil_ratio_133 in Hz.
    assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = false) by (apply Z.ltb_ge; change (((Znth i nums 0) % (Znth i dens 0)) <= 0); exact PreH1).
    rewrite H in Hz.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hpre].
    specialize (Hpre i ltac:(lia)).
    cbn in Hpre.
    destruct Hpre as [_ [_ [Hz _]]].
    unfold ceil_ratio_133 in Hz.
    assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = false) by (apply Z.ltb_ge; change (((Znth i nums 0) % (Znth i dens 0)) <= 0); exact PreH1).
    rewrite H in Hz.
    lia.
Qed.

Lemma proof_of_sum_squares_entail_wit_1_split_goal_1 : sum_squares_entail_wit_1_split_goal_1.
Proof.
  unfold problem_133_prefix_z.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + apply proof_of_sum_squares_entail_wit_1_split_goal_1; auto.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_1_split_goal_1 : sum_squares_entail_wit_2_1_split_goal_1.
Proof.
  unfold problem_133_prefix_z in *.
  subst sum.
  change (sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)).
  change (sum_squares_ratio_133 (sublist 0 i nums) (sublist 0 i dens)) in PreH10.
  unfold sum_squares_ratio_133 at 2.
  rewrite (sublist_split 0 (i + 1) i nums) by lia.
  rewrite (sublist_split 0 (i + 1) i dens) by lia.
  rewrite (sublist_single 0 i nums) by lia.
  rewrite (sublist_single 0 i dens) by lia.
  unfold ceil_ratio_133.
  assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = true) by (apply Z.ltb_lt; change (0 < ((Znth i nums 0) % (Znth i dens 0))); exact PreH1).
  rewrite H.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_1 : sum_squares_entail_wit_2_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + apply proof_of_sum_squares_entail_wit_2_1_split_goal_1; auto.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_2_split_goal_1 : sum_squares_entail_wit_2_2_split_goal_1.
Proof.
  unfold problem_133_prefix_z in *.
  subst sum.
  change (sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)).
  change (sum_squares_ratio_133 (sublist 0 i nums) (sublist 0 i dens)) in PreH10.
  unfold sum_squares_ratio_133 at 2.
  rewrite (sublist_split 0 (i + 1) i nums) by lia.
  rewrite (sublist_split 0 (i + 1) i dens) by lia.
  rewrite (sublist_single 0 i nums) by lia.
  rewrite (sublist_single 0 i dens) by lia.
  unfold ceil_ratio_133.
  assert ((0 <? ((Znth i nums 0) mod Znth i dens 0)) = false) by (apply Z.ltb_ge; change (((Znth i nums 0) % (Znth i dens 0)) <= 0); exact PreH1).
  rewrite H.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_2 : sum_squares_entail_wit_2_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + apply proof_of_sum_squares_entail_wit_2_2_split_goal_1; auto.
Qed.

Lemma proof_of_sum_squares_return_wit_1_split_goal_1 : sum_squares_return_wit_1_split_goal_1.
Proof.
  unfold problem_133_spec_z.
  unfold problem_133_prefix_z in PreH9.
  assert (i = size_pre) by lia.
  subst i.
  rewrite PreH9.
  rewrite PreH4, PreH5.
  rewrite Zlength_correct.
  rewrite firstn_all2 by lia.
  rewrite Zlength_correct.
  rewrite firstn_all2 by lia.
  reflexivity.
Qed.

Lemma proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - apply proof_of_sum_squares_return_wit_1_split_goal_1; auto.
Qed.
