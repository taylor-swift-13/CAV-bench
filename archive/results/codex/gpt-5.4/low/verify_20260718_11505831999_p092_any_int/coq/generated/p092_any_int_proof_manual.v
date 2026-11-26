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
From SimpleC.EE.CAV.verify_20260718_11505831999_p092_any_int Require Import p092_any_int_goal.
From SimpleC.EE.CAV.verify_20260718_11505831999_p092_any_int Require Import p092_any_int_proof_auto.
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
  dump_pre_spatial.
  destruct PreH4 as (_ & _ & _ & _ & _ & Hbc).
  exact (proj2 Hbc).
Qed.

Lemma proof_of_any_int_safety_wit_7_split_goal_2 : any_int_safety_wit_7_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  destruct PreH4 as (_ & _ & _ & _ & _ & Hbc).
  exact (proj1 Hbc).
Qed.

Lemma proof_of_any_int_safety_wit_7 : any_int_safety_wit_7.
Proof.
  left.
  pre_process.
  split.
  - hnf.
    intro Hgt.
    apply Z.compare_gt_iff in Hgt.
    destruct PreH4 as (_ & _ & _ & _ & _ & Hbc).
    lia.
  - hnf.
    intro Hgt.
    apply Z.compare_gt_iff in Hgt.
    destruct PreH4 as (_ & _ & _ & _ & _ & Hbc).
    lia.
Qed.

Lemma proof_of_any_int_safety_wit_8_split_goal_1 : any_int_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  destruct PreH5 as (_ & _ & _ & _ & Hac & _).
  exact (proj2 Hac).
Qed.

Lemma proof_of_any_int_safety_wit_8_split_goal_2 : any_int_safety_wit_8_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  destruct PreH5 as (_ & _ & _ & _ & Hac & _).
  exact (proj1 Hac).
Qed.

Lemma proof_of_any_int_safety_wit_8 : any_int_safety_wit_8.
Proof.
  left.
  pre_process.
  split.
  - hnf.
    intro Hgt.
    apply Z.compare_gt_iff in Hgt.
    destruct PreH5 as (_ & _ & _ & _ & Hac & _).
    lia.
  - hnf.
    intro Hgt.
    apply Z.compare_gt_iff in Hgt.
    destruct PreH5 as (_ & _ & _ & _ & Hac & _).
    lia.
Qed.

Lemma proof_of_any_int_safety_wit_9_split_goal_1 : any_int_safety_wit_9_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  destruct PreH6 as (_ & _ & _ & Hab & _ & _).
  exact (proj2 Hab).
Qed.

Lemma proof_of_any_int_safety_wit_9_split_goal_2 : any_int_safety_wit_9_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  destruct PreH6 as (_ & _ & _ & Hab & _ & _).
  exact (proj1 Hab).
Qed.

Lemma proof_of_any_int_safety_wit_9 : any_int_safety_wit_9.
Proof.
  left.
  pre_process.
  split.
  - hnf.
    intro Hgt.
    apply Z.compare_gt_iff in Hgt.
    destruct PreH6 as (_ & _ & _ & Hab & _ & _).
    lia.
  - hnf.
    intro Hgt.
    apply Z.compare_gt_iff in Hgt.
    destruct PreH6 as (_ & _ & _ & Hab & _ & _).
    lia.
Qed.

Lemma proof_of_any_int_return_wit_1_split_goal_1 : any_int_return_wit_1_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z.
  right; split; [reflexivity|].
  intros (Ha & Hb & Hc & Hsum).
  destruct PreH7 as [Ha01 [Hb01 [Hc01 _]]].
  lia.
Qed.

Lemma proof_of_any_int_return_wit_1 : any_int_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  apply proof_of_any_int_return_wit_1_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_2_split_goal_1 : any_int_return_wit_2_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z.
  left; split; [reflexivity|].
  destruct PreH6 as [Ha01 [Hb01 [Hc01 _]]].
  split; [lia|].
  split; [lia|].
  split; [lia|].
  right; left; exact PreH1.
Qed.

Lemma proof_of_any_int_return_wit_2 : any_int_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  apply proof_of_any_int_return_wit_2_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_3_split_goal_1 : any_int_return_wit_3_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z.
  left; split; [reflexivity|].
  destruct PreH5 as [Ha01 [Hb01 [Hc01 _]]].
  split; [lia|].
  split; [lia|].
  split; [lia|].
  left; exact PreH1.
Qed.

Lemma proof_of_any_int_return_wit_3 : any_int_return_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  apply proof_of_any_int_return_wit_3_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_4_split_goal_1 : any_int_return_wit_4_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z.
  left; split; [reflexivity|].
  destruct PreH7 as [Ha01 [Hb01 [Hc01 _]]].
  split; [lia|].
  split; [lia|].
  split; [lia|].
  right; right; exact PreH1.
Qed.

Lemma proof_of_any_int_return_wit_4 : any_int_return_wit_4.
Proof.
  left.
  pre_process.
  entailer!.
  apply proof_of_any_int_return_wit_4_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_5_split_goal_1 : any_int_return_wit_5_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z.
  right; split; [reflexivity|].
  intros (_ & _ & Hc & _).
  lia.
Qed.

Lemma proof_of_any_int_return_wit_5 : any_int_return_wit_5.
Proof.
  left.
  pre_process.
  entailer!.
  apply proof_of_any_int_return_wit_5_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_6_split_goal_1 : any_int_return_wit_6_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z.
  right; split; [reflexivity|].
  intros (_ & Hb & _ & _).
  lia.
Qed.

Lemma proof_of_any_int_return_wit_6 : any_int_return_wit_6.
Proof.
  left.
  pre_process.
  entailer!.
  apply proof_of_any_int_return_wit_6_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_7_split_goal_1 : any_int_return_wit_7_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z.
  right; split; [reflexivity|].
  intros (Ha & _).
  lia.
Qed.

Lemma proof_of_any_int_return_wit_7 : any_int_return_wit_7.
Proof.
  left.
  pre_process.
  entailer!.
  apply proof_of_any_int_return_wit_7_split_goal_1; auto.
Qed.
