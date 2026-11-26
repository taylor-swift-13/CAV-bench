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
From SimpleC.EE.CAV.verify_20260716_00485716026_p092_any_int Require Import p092_any_int_goal.
From SimpleC.EE.CAV.verify_20260716_00485716026_p092_any_int Require Import p092_any_int_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p092_any_int.
Local Open Scope sac.

Lemma proof_of_any_int_safety_wit_7_split_goal_1 : any_int_safety_wit_7_split_goal_1.
Proof.
  pre_process.
  unfold problem_92_pre_z in PreH4.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_any_int_safety_wit_7_split_goal_2 : any_int_safety_wit_7_split_goal_2.
Proof.
  pre_process.
  unfold problem_92_pre_z in PreH4.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_any_int_safety_wit_7 : any_int_safety_wit_7.
Proof.
  unfold any_int_safety_wit_7.
  left.
  pre_process.
  unfold problem_92_pre_z in PreH4.
  split_pures.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_any_int_safety_wit_8_split_goal_1 : any_int_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  unfold problem_92_pre_z in PreH5.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_any_int_safety_wit_8_split_goal_2 : any_int_safety_wit_8_split_goal_2.
Proof.
  pre_process.
  unfold problem_92_pre_z in PreH5.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_any_int_safety_wit_8 : any_int_safety_wit_8.
Proof.
  unfold any_int_safety_wit_8.
  left.
  pre_process.
  unfold problem_92_pre_z in PreH5.
  split_pures.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_any_int_safety_wit_9_split_goal_1 : any_int_safety_wit_9_split_goal_1.
Proof.
  pre_process.
  unfold problem_92_pre_z in PreH6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_any_int_safety_wit_9_split_goal_2 : any_int_safety_wit_9_split_goal_2.
Proof.
  pre_process.
  unfold problem_92_pre_z in PreH6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_any_int_safety_wit_9 : any_int_safety_wit_9.
Proof.
  unfold any_int_safety_wit_9.
  left.
  pre_process.
  unfold problem_92_pre_z in PreH6.
  split_pures.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_any_int_return_wit_1_split_goal_1 : any_int_return_wit_1_split_goal_1.
Proof.
  intros.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [lia |].
  intro Hmath.
  destruct Hmath as (_ & _ & _ & Hsum).
  destruct Hsum as [Hsum | [Hsum | Hsum]]; lia.
Qed.

Lemma proof_of_any_int_return_wit_1 : any_int_return_wit_1.
Proof.
  unfold any_int_return_wit_1.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_any_int_return_wit_1_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_2_split_goal_1 : any_int_return_wit_2_split_goal_1.
Proof.
  intros c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
         Hsum Hneq Hc_nonzero Hb_nonzero Ha_nonzero Hpre.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct Hpre as [[Ha0 | Ha1] [[Hb0 | Hb1] [[Hc0 | Hc1] Hbounds]]]; lia.
Qed.

Lemma proof_of_any_int_return_wit_2 : any_int_return_wit_2.
Proof.
  unfold any_int_return_wit_2.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_any_int_return_wit_2_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_3_split_goal_1 : any_int_return_wit_3_split_goal_1.
Proof.
  intros c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
         Hsum Hc_nonzero Hb_nonzero Ha_nonzero Hpre.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct Hpre as [[Ha0 | Ha1] [[Hb0 | Hb1] [[Hc0 | Hc1] Hbounds]]]; lia.
Qed.

Lemma proof_of_any_int_return_wit_3 : any_int_return_wit_3.
Proof.
  unfold any_int_return_wit_3.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_any_int_return_wit_3_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_4_split_goal_1 : any_int_return_wit_4_split_goal_1.
Proof.
  intros c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
         Hsum Hb_neq Ha_neq Hc_nonzero Hb_nonzero Ha_nonzero Hpre.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct Hpre as [[Ha0 | Ha1] [[Hb0 | Hb1] [[Hc0 | Hc1] Hbounds]]]; lia.
Qed.

Lemma proof_of_any_int_return_wit_4 : any_int_return_wit_4.
Proof.
  unfold any_int_return_wit_4.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_any_int_return_wit_4_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_5_split_goal_1 : any_int_return_wit_5_split_goal_1.
Proof.
  intros.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [lia |].
  intro Hmath.
  destruct Hmath as (_ & _ & Hc & _).
  lia.
Qed.

Lemma proof_of_any_int_return_wit_5 : any_int_return_wit_5.
Proof.
  unfold any_int_return_wit_5.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_any_int_return_wit_5_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_6_split_goal_1 : any_int_return_wit_6_split_goal_1.
Proof.
  intros.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [lia |].
  intro Hmath.
  destruct Hmath as (_ & Hb & _ & _).
  lia.
Qed.

Lemma proof_of_any_int_return_wit_6 : any_int_return_wit_6.
Proof.
  unfold any_int_return_wit_6.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_any_int_return_wit_6_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_7_split_goal_1 : any_int_return_wit_7_split_goal_1.
Proof.
  intros.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [lia |].
  intro Hmath.
  destruct Hmath as (Ha & _ & _ & _).
  lia.
Qed.

Lemma proof_of_any_int_return_wit_7 : any_int_return_wit_7.
Proof.
  unfold any_int_return_wit_7.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_any_int_return_wit_7_split_goal_1; auto.
Qed.
