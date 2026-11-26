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
From SimpleC.EE.CAV.verify_20260613_18062114356_p046_fib4 Require Import p046_fib4_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p046_fib4.
Local Open Scope sac.

Lemma proof_of_p046_fib4_safety_wit_16 : p046_fib4_safety_wit_16.
Proof.
  unfold p046_fib4_safety_wit_16.
  pre_process.
  split_pures.
  all: dump_pre_spatial;
       repeat match goal with
              | H : ?x = fib4 _ |- _ => rewrite H
              end;
       match goal with
       | H : fib4_step_int_range _ |- _ =>
           pose proof (H i ltac:(lia)) as Hstep;
           destruct Hstep as [[? ?] [[? ?] [? ?]]]
       end;
       lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_17 : p046_fib4_safety_wit_17.
Proof.
  unfold p046_fib4_safety_wit_17.
  pre_process.
  split_pures.
  all: dump_pre_spatial;
       repeat match goal with
              | H : ?x = fib4 _ |- _ => rewrite H
              end;
       match goal with
       | H : fib4_step_int_range _ |- _ =>
           pose proof (H i ltac:(lia)) as Hstep;
           destruct Hstep as [[? ?] [[? ?] [? ?]]]
       end;
       lia.
Qed.

Lemma proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try (unfold fib4, fib4_fuel; compute; reflexivity).
Qed.

Lemma proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: repeat match goal with
                | H : ?x = fib4 _ |- _ => rewrite H
                end;
       try reflexivity.
    all: match goal with
         | H : fib4_step_int_range _ |- _ =>
             pose proof (H (i + 1) ltac:(lia)) as Hstep;
             destruct Hstep as [[? ?] [[? ?] [? ?]]]
         end;
       lia.
Qed.

Lemma proof_of_p046_fib4_return_wit_1 : p046_fib4_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    assert (i = n_pre + 1) by lia.
    split; [lia |].
    repeat match goal with
           | H : ?x = fib4 _ |- _ => rewrite H
           end.
    rewrite H by lia.
    reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split; [lia |].
    rewrite H.
    unfold fib4, fib4_fuel; compute; reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split; [lia |].
    rewrite H.
    unfold fib4, fib4_fuel; compute; reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split; [lia |].
    rewrite H.
    unfold fib4, fib4_fuel; compute; reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split; [lia |].
    rewrite H.
    unfold fib4, fib4_fuel; compute; reflexivity.
Qed.
