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
From SimpleC.EE.CAV.verify_20260703_15004629395_p139_special_factorial Require Import p139_special_factorial_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p139_special_factorial.
Local Open Scope sac.

(* Helper lemmas *)

Lemma factorial_step_bounded : forall i, 1 <= i <= 8 -> factorial (i - 1) * i = factorial i.
Proof.
  intros i [Hi1 Hi8].
  assert (i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
  destruct H as [H | [H | [H | [H | [H | [H | [H | H]]]]]]];
  subst; reflexivity.
Qed.

Lemma bfact_coq_step_bounded : forall i, 1 <= i <= 8 -> bfact_coq (i - 1) * factorial i = bfact_coq i.
Proof.
  intros i [Hi1 Hi8].
  assert (i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
  destruct H as [H | [H | [H | [H | [H | [H | [H | H]]]]]]];
  subst; reflexivity.
Qed.

Lemma fact_mul_le_bound : forall i fact,
  1 <= i -> i <= 8 -> fact = factorial (i - 1) ->
  fact * i <= 9223372036854775807.
Proof.
  intros i fact Hi1 Hi8 Hf.
  rewrite Hf, (factorial_step_bounded i (conj Hi1 Hi8)).
  assert (i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
  destruct H as [H | [H | [H | [H | [H | [H | [H | H]]]]]]]; subst.
  - replace (factorial 1) with 1 by reflexivity. lia.
  - replace (factorial 2) with 2 by reflexivity. lia.
  - replace (factorial 3) with 6 by reflexivity. lia.
  - replace (factorial 4) with 24 by reflexivity. lia.
  - replace (factorial 5) with 120 by reflexivity. lia.
  - replace (factorial 6) with 720 by reflexivity. lia.
  - replace (factorial 7) with 5040 by reflexivity. lia.
  - replace (factorial 8) with 40320 by reflexivity. lia.
Qed.

Lemma bfact_mul_le_bound : forall i bfact fact,
  1 <= i -> i <= 8 -> bfact = bfact_coq (i - 1) -> fact = factorial (i - 1) ->
  bfact * (fact * i) <= 9223372036854775807.
Proof.
  intros i bfact fact Hi1 Hi8 Hb Hf.
  rewrite Hb, Hf, (factorial_step_bounded i (conj Hi1 Hi8)), (bfact_coq_step_bounded i (conj Hi1 Hi8)).
  assert (i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
  destruct H as [H | [H | [H | [H | [H | [H | [H | H]]]]]]]; subst.
  - replace (bfact_coq 1) with 1 by reflexivity. lia.
  - replace (bfact_coq 2) with 2 by reflexivity. lia.
  - replace (bfact_coq 3) with 12 by reflexivity. lia.
  - replace (bfact_coq 4) with 288 by reflexivity. lia.
  - replace (bfact_coq 5) with 34560 by reflexivity. lia.
  - replace (bfact_coq 6) with 24883200 by reflexivity. lia.
  - replace (bfact_coq 7) with 125411328000 by reflexivity. lia.
  - replace (bfact_coq 8) with 5056584744960000 by reflexivity. lia.
Qed.

Lemma factorial_step_eq : forall i fact,
  1 <= i -> i <= 8 -> fact = factorial (i - 1) ->
  fact * i = factorial i.
Proof.
  intros i fact Hi1 Hi8 Hf.
  rewrite Hf. apply factorial_step_bounded. lia.
Qed.

Lemma bfact_step_eq : forall i bfact fact,
  1 <= i -> i <= 8 -> bfact = bfact_coq (i - 1) -> fact = factorial (i - 1) ->
  bfact * (fact * i) = bfact_coq i.
Proof.
  intros i bfact fact Hi1 Hi8 Hb Hf.
  rewrite Hb, Hf, (factorial_step_bounded i (conj Hi1 Hi8)).
  apply bfact_coq_step_bounded. lia.
Qed.

(* Witness proofs *)

Lemma proof_of_p139_special_factorial_safety_wit_4 : p139_special_factorial_safety_wit_4.
Proof.
  pre_process.
  split.
  - change (fact * i <= 9223372036854775807).
    eapply fact_mul_le_bound; [lia | lia | eassumption].
  - change (-9223372036854775808 <= fact * i).
    assert (0 <= fact * i) by nia. lia.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Proof.
  pre_process.
  split.
  - change (bfact * (fact * i) <= 9223372036854775807).
    eapply bfact_mul_le_bound; [lia | lia | eassumption | eassumption].
  - change (-9223372036854775808 <= bfact * (fact * i)).
    assert (0 <= bfact * (fact * i)) by nia. lia.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split.
    all: try dump_pre_spatial; try lia; try nia;
         try (replace (i + 1 - 1) with i by lia;
              eapply factorial_step_eq; [lia | lia | eassumption]);
         try (replace (i + 1 - 1) with i by lia;
              eapply bfact_step_eq; [lia | lia | eassumption | eassumption]);
         try (change (1 <= n_pre); lia);
         try (change (n_pre <= 8); lia);
         try (change (1 <= i + 1); lia);
         try (change (i + 1 <= n_pre + 1); lia);
         try (change (0 <= fact * i); nia);
         try (change (0 <= bfact * (fact * i));
              assert (0 <= fact * i) by nia; nia).
Qed.

Lemma proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_139_spec.
    assert (Hi: i - 1 = n_pre) by lia.
    rewrite <- Hi.
    eassumption.
Qed.
