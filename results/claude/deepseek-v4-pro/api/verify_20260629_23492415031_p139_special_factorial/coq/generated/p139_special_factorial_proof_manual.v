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
From SimpleC.EE.CAV.verify_20260629_23492415031_p139_special_factorial Require Import p139_special_factorial_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p139_special_factorial.
Local Open Scope sac.

Lemma proof_of_p139_special_factorial_safety_wit_4 : p139_special_factorial_safety_wit_4.
Proof.
  unfold p139_special_factorial_safety_wit_4.
  pre_process.
  assert (Hi8: i <= 8) by lia.
  assert (Hpos: i >= 1) by lia.
  split_pures.
  - dump_pre_spatial.
    rewrite H2.
    clear -Hi8 Hpos.
    assert (Hvals: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    repeat (match goal with [H: _ \/ _ |- _] => destruct H as [H|H] end); subst i;
      unfold factorial, factorial_fuel, bfact_coq, bfact_fuel; simpl; lia.
  - dump_pre_spatial.
    rewrite H2.
    clear -Hi8 Hpos.
    assert (Hvals: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    repeat (match goal with [H: _ \/ _ |- _] => destruct H as [H|H] end); subst i;
      unfold factorial, factorial_fuel, bfact_coq, bfact_fuel; simpl; lia.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Proof.
  unfold p139_special_factorial_safety_wit_5.
  pre_process.
  assert (Hi8: i <= 8) by lia.
  assert (Hpos: i >= 1) by lia.
  split_pures.
  - dump_pre_spatial.
    rewrite H2, H3.
    clear -Hi8 Hpos.
    assert (Hvals: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    repeat (match goal with [H: _ \/ _ |- _] => destruct H as [H|H] end); subst i;
      unfold factorial, factorial_fuel, bfact_coq, bfact_fuel; simpl; lia.
  - dump_pre_spatial.
    rewrite H2, H3.
    clear -Hi8 Hpos.
    assert (Hvals: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    repeat (match goal with [H: _ \/ _ |- _] => destruct H as [H|H] end); subst i;
      unfold factorial, factorial_fuel, bfact_coq, bfact_fuel; simpl; lia.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Proof.
  unfold p139_special_factorial_entail_wit_1.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Proof.
  unfold p139_special_factorial_entail_wit_2.
  pre_process.
  assert (Hi8: i <= 8) by lia.
  assert (Hpos: i >= 1) by lia.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H2.
      clear -Hi8 Hpos.
      assert (Hvals: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      repeat (match goal with [H: _ \/ _ |- _] => destruct H as [H|H] end); subst i;
        compute; reflexivity.
    + dump_pre_spatial.
      rewrite H2, H3.
      clear -Hi8 Hpos.
      assert (Hvals: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      repeat (match goal with [H: _ \/ _ |- _] => destruct H as [H|H] end); subst i;
        compute; reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.
Proof.
  unfold p139_special_factorial_return_wit_1.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    dump_pre_spatial.
    assert (i = n_pre + 1) by lia.
    subst i.
    rewrite H3.
    unfold problem_139_spec.
    replace (n_pre + 1 - 1) with n_pre by lia.
    reflexivity.
Qed.

