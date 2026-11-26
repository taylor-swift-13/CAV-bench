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
From SimpleC.EE.CAV.verify_20260718_04295022832_p092_any_int Require Import p092_any_int_goal.
From SimpleC.EE.CAV.verify_20260718_04295022832_p092_any_int Require Import p092_any_int_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p092_any_int.
Local Open Scope sac.

Lemma proof_of_any_int_safety_wit_7_split_goal_1 : any_int_safety_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_safety_wit_7_split_goal_2 : any_int_safety_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_any_int_safety_wit_7 : any_int_safety_wit_7.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hpre : problem_92_pre_z _ _ _ _ _ _ |- _ =>
        unfold problem_92_pre_z in Hpre;
        destruct Hpre as [_ [_ [_ [Hab [Hac Hbc]]]]];
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | Hpre : problem_92_pre_z _ _ _ _ _ _ |- _ =>
        unfold problem_92_pre_z in Hpre;
        destruct Hpre as [_ [_ [_ [Hab [Hac Hbc]]]]];
        lia
    end.
Qed.

Lemma proof_of_any_int_safety_wit_8_split_goal_1 : any_int_safety_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_safety_wit_8_split_goal_2 : any_int_safety_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_any_int_safety_wit_8 : any_int_safety_wit_8.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hpre : problem_92_pre_z _ _ _ _ _ _ |- _ =>
        unfold problem_92_pre_z in Hpre;
        destruct Hpre as [_ [_ [_ [Hab [Hac Hbc]]]]];
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | Hpre : problem_92_pre_z _ _ _ _ _ _ |- _ =>
        unfold problem_92_pre_z in Hpre;
        destruct Hpre as [_ [_ [_ [Hab [Hac Hbc]]]]];
        lia
    end.
Qed.

Lemma proof_of_any_int_safety_wit_9_split_goal_1 : any_int_safety_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_safety_wit_9_split_goal_2 : any_int_safety_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_any_int_safety_wit_9 : any_int_safety_wit_9.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hpre : problem_92_pre_z _ _ _ _ _ _ |- _ =>
        unfold problem_92_pre_z in Hpre;
        destruct Hpre as [_ [_ [_ [Hab [Hac Hbc]]]]];
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | Hpre : problem_92_pre_z _ _ _ _ _ _ |- _ =>
        unfold problem_92_pre_z in Hpre;
        destruct Hpre as [_ [_ [_ [Hab [Hac Hbc]]]]];
        lia
    end.
Qed.

Lemma proof_of_any_int_return_wit_1_split_goal_1 : any_int_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_return_wit_1 : any_int_return_wit_1.
Proof.
  left.
  pre_process.
  assert (problem_92_spec_z a_pre b_pre c_pre a_is_int_pre b_is_int_pre c_is_int_pre 0) as Hspec.
  {
    unfold problem_92_spec_z, problem_92_math_z.
    right.
    split; [lia |].
    intros [_ [_ [_ Hsum]]].
    destruct Hsum as [Heq | [Heq | Heq]]; lia.
  }
  entailer!.
Qed.

Lemma proof_of_any_int_return_wit_2_split_goal_1 : any_int_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_return_wit_2 : any_int_return_wit_2.
Proof.
  left.
  pre_process.
  assert (problem_92_spec_z a_pre b_pre c_pre a_is_int_pre b_is_int_pre c_is_int_pre 1) as Hspec.
  {
    unfold problem_92_spec_z, problem_92_math_z.
    left.
    split; [lia |].
    match goal with
    | Hpre : problem_92_pre_z _ _ _ _ _ _ |- _ =>
        unfold problem_92_pre_z in Hpre;
        destruct Hpre as [Ha [Hb [Hc _]]]
    end.
    repeat split; try lia.
  }
  entailer!.
Qed.

Lemma proof_of_any_int_return_wit_3_split_goal_1 : any_int_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_return_wit_3 : any_int_return_wit_3.
Proof.
  left.
  pre_process.
  assert (problem_92_spec_z a_pre b_pre c_pre a_is_int_pre b_is_int_pre c_is_int_pre 1) as Hspec.
  {
    unfold problem_92_spec_z, problem_92_math_z.
    left.
    split; [lia |].
    match goal with
    | Hpre : problem_92_pre_z _ _ _ _ _ _ |- _ =>
        unfold problem_92_pre_z in Hpre;
        destruct Hpre as [Ha [Hb [Hc _]]]
    end.
    repeat split; try lia.
  }
  entailer!.
Qed.

Lemma proof_of_any_int_return_wit_4_split_goal_1 : any_int_return_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_return_wit_4 : any_int_return_wit_4.
Proof.
  left.
  pre_process.
  assert (problem_92_spec_z a_pre b_pre c_pre a_is_int_pre b_is_int_pre c_is_int_pre 1) as Hspec.
  {
    unfold problem_92_spec_z, problem_92_math_z.
    left.
    split; [lia |].
    match goal with
    | Hpre : problem_92_pre_z _ _ _ _ _ _ |- _ =>
        unfold problem_92_pre_z in Hpre;
        destruct Hpre as [Ha [Hb [Hc _]]]
    end.
    repeat split; try lia.
  }
  entailer!.
Qed.

Lemma proof_of_any_int_return_wit_5_split_goal_1 : any_int_return_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_return_wit_5 : any_int_return_wit_5.
Proof.
  left.
  pre_process.
  assert (problem_92_spec_z a_pre b_pre c_pre a_is_int_pre b_is_int_pre c_is_int_pre 0) as Hspec.
  {
    unfold problem_92_spec_z, problem_92_math_z.
    right.
    split; [lia |].
    intros [_ [_ [Hc _]]].
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_any_int_return_wit_6_split_goal_1 : any_int_return_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_return_wit_6 : any_int_return_wit_6.
Proof.
  left.
  pre_process.
  assert (problem_92_spec_z a_pre b_pre c_pre a_is_int_pre b_is_int_pre c_is_int_pre 0) as Hspec.
  {
    unfold problem_92_spec_z, problem_92_math_z.
    right.
    split; [lia |].
    intros [_ [Hb _]].
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_any_int_return_wit_7_split_goal_1 : any_int_return_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_any_int_return_wit_7 : any_int_return_wit_7.
Proof.
  left.
  pre_process.
  assert (problem_92_spec_z a_pre b_pre c_pre a_is_int_pre b_is_int_pre c_is_int_pre 0) as Hspec.
  {
    unfold problem_92_spec_z, problem_92_math_z.
    right.
    split; [lia |].
    intros [Ha _].
    lia.
  }
  entailer!.
Qed.
