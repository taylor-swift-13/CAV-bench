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
From SimpleC.EE.CAV.verify_20260716_23202222961_p092_any_int Require Import p092_any_int_goal.
From SimpleC.EE.CAV.verify_20260716_23202222961_p092_any_int Require Import p092_any_int_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p092_any_int.
Local Open Scope sac.

Lemma proof_of_any_int_safety_wit_7 : any_int_safety_wit_7.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_pre_z in *; lia.
Qed.

Lemma proof_of_any_int_safety_wit_8 : any_int_safety_wit_8.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_pre_z in *; lia.
Qed.

Lemma proof_of_any_int_safety_wit_9 : any_int_safety_wit_9.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_pre_z in *; lia.
Qed.

Lemma proof_of_any_int_return_wit_1 : any_int_return_wit_1.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H; try lia
  end;
  first [
    left; split; [lia | repeat split; try lia]
  | right; split; [lia | intro Hmath; repeat match goal with
                                      | H : _ /\ _ |- _ => destruct H
                                      | H : _ \/ _ |- _ => destruct H
                                      end; lia]
  ].
Qed.

Lemma proof_of_any_int_return_wit_2 : any_int_return_wit_2.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H; try lia
  end;
  first [
    left; split; [lia | repeat split; try lia]
  | right; split; [lia | intro Hmath; repeat match goal with
                                      | H : _ /\ _ |- _ => destruct H
                                      | H : _ \/ _ |- _ => destruct H
                                      end; lia]
  ].
Qed.

Lemma proof_of_any_int_return_wit_3 : any_int_return_wit_3.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H; try lia
  end;
  first [
    left; split; [lia | repeat split; try lia]
  | right; split; [lia | intro Hmath; repeat match goal with
                                      | H : _ /\ _ |- _ => destruct H
                                      | H : _ \/ _ |- _ => destruct H
                                      end; lia]
  ].
Qed.

Lemma proof_of_any_int_return_wit_4 : any_int_return_wit_4.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H; try lia
  end;
  first [
    left; split; [lia | repeat split; try lia]
  | right; split; [lia | intro Hmath; repeat match goal with
                                      | H : _ /\ _ |- _ => destruct H
                                      | H : _ \/ _ |- _ => destruct H
                                      end; lia]
  ].
Qed.

Lemma proof_of_any_int_return_wit_5 : any_int_return_wit_5.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H; try lia
  end;
  first [
    left; split; [lia | repeat split; try lia]
  | right; split; [lia | intro Hmath; repeat match goal with
                                      | H : _ /\ _ |- _ => destruct H
                                      | H : _ \/ _ |- _ => destruct H
                                      end; lia]
  ].
Qed.

Lemma proof_of_any_int_return_wit_6 : any_int_return_wit_6.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H; try lia
  end;
  first [
    left; split; [lia | repeat split; try lia]
  | right; split; [lia | intro Hmath; repeat match goal with
                                      | H : _ /\ _ |- _ => destruct H
                                      | H : _ \/ _ |- _ => destruct H
                                      end; lia]
  ].
Qed.

Lemma proof_of_any_int_return_wit_7 : any_int_return_wit_7.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H; try lia
  end;
  first [
    left; split; [lia | repeat split; try lia]
  | right; split; [lia | intro Hmath; repeat match goal with
                                      | H : _ /\ _ |- _ => destruct H
                                      | H : _ \/ _ |- _ => destruct H
                                      end; lia]
  ].
Qed.
