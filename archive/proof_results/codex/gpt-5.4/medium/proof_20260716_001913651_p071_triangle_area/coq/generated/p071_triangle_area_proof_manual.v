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
From SimpleC.EE.CAV.proof_20260716_001913651_p071_triangle_area Require Import p071_triangle_area_goal.
From SimpleC.EE.CAV.proof_20260716_001913651_p071_triangle_area Require Import p071_triangle_area_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p071_triangle_area.
Local Open Scope sac.

Lemma proof_of_triangle_area_safety_wit_10_split_goal_1 : triangle_area_safety_wit_10_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z in PreH4.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_10_split_goal_2 : triangle_area_safety_wit_10_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_triangle_area_safety_wit_10 : triangle_area_safety_wit_10.
Proof.
  left. intros.
  split.
  - change (a_pre + b_pre <= 2147483647).
    unfold problem_71_pre_z in PreH4.
    lia.
  - change (-2147483648 <= a_pre + b_pre).
    unfold problem_71_pre_z in PreH4.
    lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_11_split_goal_1 : triangle_area_safety_wit_11_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z in PreH5.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_11_split_goal_2 : triangle_area_safety_wit_11_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_triangle_area_safety_wit_11 : triangle_area_safety_wit_11.
Proof.
  left. intros.
  split.
  - change (a_pre + c_pre <= 2147483647).
    unfold problem_71_pre_z in PreH5.
    lia.
  - change (-2147483648 <= a_pre + c_pre).
    unfold problem_71_pre_z in PreH5.
    lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_12_split_goal_1 : triangle_area_safety_wit_12_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z in PreH6.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_12_split_goal_2 : triangle_area_safety_wit_12_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_triangle_area_safety_wit_12 : triangle_area_safety_wit_12.
Proof.
  left. intros.
  split.
  - change (b_pre + c_pre <= 2147483647).
    unfold problem_71_pre_z in PreH6.
    lia.
  - change (-2147483648 <= b_pre + c_pre).
    unfold problem_71_pre_z in PreH6.
    lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_19_split_goal_1 : triangle_area_safety_wit_19_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z in PreH7.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_19_split_goal_2 : triangle_area_safety_wit_19_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_triangle_area_safety_wit_19 : triangle_area_safety_wit_19.
Proof.
  left. intros.
  split.
  - change (a_pre + b_pre + c_pre <= 2147483647).
    unfold problem_71_pre_z in PreH7.
    lia.
  - change (-2147483648 <= a_pre + b_pre + c_pre).
    unfold problem_71_pre_z in PreH7.
    lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_20_split_goal_1 : triangle_area_safety_wit_20_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z in PreH7.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_20_split_goal_2 : triangle_area_safety_wit_20_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_triangle_area_safety_wit_20 : triangle_area_safety_wit_20.
Proof.
  left. intros.
  split.
  - change (a_pre + b_pre <= 2147483647).
    unfold problem_71_pre_z in PreH7.
    lia.
  - change (-2147483648 <= a_pre + b_pre).
    unfold problem_71_pre_z in PreH7.
    lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_28_split_goal_1 : triangle_area_safety_wit_28_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z, heron_radicand_71_z in PreH7.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_28_split_goal_2 : triangle_area_safety_wit_28_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z, heron_radicand_71_z in PreH7.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_28 : triangle_area_safety_wit_28.
Proof.
  left. intros.
  split.
  - change ((((a_pre + b_pre + c_pre) * (- a_pre + b_pre + c_pre) *
             (a_pre - b_pre + c_pre) * (a_pre + b_pre - c_pre)) <= 2147483647)).
    unfold problem_71_pre_z, heron_radicand_71_z in PreH7.
    lia.
  - change (-2147483648 <= ((a_pre + b_pre + c_pre) * (- a_pre + b_pre + c_pre) *
            (a_pre - b_pre + c_pre) * (a_pre + b_pre - c_pre))).
    unfold problem_71_pre_z, heron_radicand_71_z in PreH7.
    lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_29_split_goal_1 : triangle_area_safety_wit_29_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z in PreH7.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_29_split_goal_2 : triangle_area_safety_wit_29_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z in PreH7.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_29 : triangle_area_safety_wit_29.
Proof.
  left. intros.
  split.
  - change (((a_pre + b_pre + c_pre) * (- a_pre + b_pre + c_pre) *
             (a_pre - b_pre + c_pre)) <= 2147483647).
    unfold problem_71_pre_z in PreH7.
    lia.
  - change (-2147483648 <= ((a_pre + b_pre + c_pre) * (- a_pre + b_pre + c_pre) *
            (a_pre - b_pre + c_pre))).
    unfold problem_71_pre_z in PreH7.
    lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_30_split_goal_1 : triangle_area_safety_wit_30_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_71_pre_z in PreH7.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_30_split_goal_2 : triangle_area_safety_wit_30_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_triangle_area_safety_wit_30 : triangle_area_safety_wit_30.
Proof.
  left. intros.
  split.
  - change (((a_pre + b_pre + c_pre) * (- a_pre + b_pre + c_pre)) <= 2147483647).
    unfold problem_71_pre_z in PreH7.
    lia.
  - change (-2147483648 <= ((a_pre + b_pre + c_pre) * (- a_pre + b_pre + c_pre))).
    unfold problem_71_pre_z in PreH7.
    lia.
Qed.

Lemma proof_of_triangle_area_return_wit_1_split_goal_1 : triangle_area_return_wit_1_split_goal_1.
Proof.
  unfold problem_71_spec_z, heron_radicand_71_z in *.
  left.
  split.
  - unfold valid_triangle_71_z.
    repeat split; lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_1 : triangle_area_return_wit_1.
Proof.
  left. pre_process.
    split.
  - change (problem_71_spec_z a_pre b_pre c_pre
      ((a_pre + b_pre + c_pre) * (- a_pre + b_pre + c_pre) *
       (a_pre - b_pre + c_pre) * (a_pre + b_pre - c_pre))).
    unfold problem_71_spec_z, heron_radicand_71_z in *.
    left.
    split.
    + unfold valid_triangle_71_z.
      repeat split; lia.
    + reflexivity.
  - exact H.
Qed.

Lemma proof_of_triangle_area_return_wit_2_split_goal_1 : triangle_area_return_wit_2_split_goal_1.
Proof.
  unfold problem_71_spec_z in *.
  right.
  split.
  - intros H.
    unfold valid_triangle_71_z in H.
    repeat match type of H with
    | _ /\ _ => destruct H
    end.
    lia.
  - lia.
Qed.

Lemma proof_of_triangle_area_return_wit_2 : triangle_area_return_wit_2.
Proof.
  left. pre_process.
  split.
  - change (problem_71_spec_z a_pre b_pre c_pre (-1)).
    unfold problem_71_spec_z in *.
    right.
    split.
    + intros Hvalid.
      unfold valid_triangle_71_z in Hvalid.
      repeat match type of Hvalid with
      | _ /\ _ => destruct Hvalid
      end.
      lia.
    + lia.
  - exact H.
Qed.

Lemma proof_of_triangle_area_return_wit_3_split_goal_1 : triangle_area_return_wit_3_split_goal_1.
Proof.
  unfold problem_71_spec_z in *.
  right.
  split.
  - intros H.
    unfold valid_triangle_71_z in H.
    repeat match type of H with
    | _ /\ _ => destruct H
    end.
    lia.
  - lia.
Qed.

Lemma proof_of_triangle_area_return_wit_3 : triangle_area_return_wit_3.
Proof.
  left. pre_process.
  split.
  - change (problem_71_spec_z a_pre b_pre c_pre (-1)).
    unfold problem_71_spec_z in *.
    right.
    split.
    + intros Hvalid.
      unfold valid_triangle_71_z in Hvalid.
      repeat match type of Hvalid with
      | _ /\ _ => destruct Hvalid
      end.
      lia.
    + lia.
  - exact H.
Qed.

Lemma proof_of_triangle_area_return_wit_4_split_goal_1 : triangle_area_return_wit_4_split_goal_1.
Proof.
  unfold problem_71_spec_z in *.
  right.
  split.
  - intros H.
    unfold valid_triangle_71_z in H.
    repeat match type of H with
    | _ /\ _ => destruct H
    end.
    lia.
  - lia.
Qed.

Lemma proof_of_triangle_area_return_wit_4 : triangle_area_return_wit_4.
Proof.
  left. pre_process.
  split.
  - change (problem_71_spec_z a_pre b_pre c_pre (-1)).
    unfold problem_71_spec_z in *.
    right.
    split.
    + intros Hvalid.
      unfold valid_triangle_71_z in Hvalid.
      repeat match type of Hvalid with
      | _ /\ _ => destruct Hvalid
      end.
      lia.
    + lia.
  - exact H.
Qed.

Lemma proof_of_triangle_area_return_wit_5_split_goal_1 : triangle_area_return_wit_5_split_goal_1.
Proof.
  unfold problem_71_spec_z in *.
  right.
  split.
  - intros H.
    unfold valid_triangle_71_z in H.
    repeat match type of H with
    | _ /\ _ => destruct H
    end.
    lia.
  - lia.
Qed.

Lemma proof_of_triangle_area_return_wit_5 : triangle_area_return_wit_5.
Proof.
  left. pre_process.
  split.
  - change (problem_71_spec_z a_pre b_pre c_pre (-1)).
    unfold problem_71_spec_z in *.
    right.
    split.
    + intros Hvalid.
      unfold valid_triangle_71_z in Hvalid.
      repeat match type of Hvalid with
      | _ /\ _ => destruct Hvalid
      end.
      lia.
    + lia.
  - exact H.
Qed.

Lemma proof_of_triangle_area_return_wit_6_split_goal_1 : triangle_area_return_wit_6_split_goal_1.
Proof.
  unfold problem_71_spec_z in *.
  right.
  split.
  - intros H.
    unfold valid_triangle_71_z in H.
    repeat match type of H with
    | _ /\ _ => destruct H
    end.
    lia.
  - lia.
Qed.

Lemma proof_of_triangle_area_return_wit_6 : triangle_area_return_wit_6.
Proof.
  left. pre_process.
  split.
  - change (problem_71_spec_z a_pre b_pre c_pre (-1)).
    unfold problem_71_spec_z in *.
    right.
    split.
    + intros Hvalid.
      unfold valid_triangle_71_z in Hvalid.
      repeat match type of Hvalid with
      | _ /\ _ => destruct Hvalid
      end.
      lia.
    + lia.
  - exact H.
Qed.

Lemma proof_of_triangle_area_return_wit_7_split_goal_1 : triangle_area_return_wit_7_split_goal_1.
Proof.
  unfold problem_71_spec_z in *.
  right.
  split.
  - intros H.
    unfold valid_triangle_71_z in H.
    repeat match type of H with
    | _ /\ _ => destruct H
    end.
    lia.
  - lia.
Qed.

Lemma proof_of_triangle_area_return_wit_7 : triangle_area_return_wit_7.
Proof.
  left. pre_process.
  split.
  - change (problem_71_spec_z a_pre b_pre c_pre (-1)).
    unfold problem_71_spec_z in *.
    right.
    split.
    + intros Hvalid.
      unfold valid_triangle_71_z in Hvalid.
      repeat match type of Hvalid with
      | _ /\ _ => destruct Hvalid
      end.
      lia.
    + lia.
  - exact H.
Qed.
