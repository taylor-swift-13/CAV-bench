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
From SimpleC.EE.CAV.verify_20260714_1815548712_p139_special_factorial Require Import p139_special_factorial_goal.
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
  pre_process.
  entailer!.
  - subst fi.
    assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
    { lia. }
    destruct Hcases as [C1 | [C2 | [C3 | [C4 | [C5 | [C6 | [C7 | C8]]]]]]];
      subst i; unfold factorial, factorial_fuel; simpl; lia.
  - subst fi.
    assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
    { lia. }
    destruct Hcases as [C1 | [C2 | [C3 | [C4 | [C5 | [C6 | [C7 | C8]]]]]]];
      subst i; unfold factorial, factorial_fuel; simpl; lia.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Proof.
  pre_process.
  entailer!.
  - subst bi fi.
    assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
    { lia. }
    destruct Hcases as [C1 | [C2 | [C3 | [C4 | [C5 | [C6 | [C7 | C8]]]]]]];
      subst i; unfold bfact_coq, bfact_fuel, factorial, factorial_fuel; simpl; lia.
  - subst bi fi.
    assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
    { lia. }
    destruct Hcases as [C1 | [C2 | [C3 | [C4 | [C5 | [C6 | [C7 | C8]]]]]]];
      subst i; unfold bfact_coq, bfact_fuel, factorial, factorial_fuel; simpl; lia.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_6 : p139_special_factorial_safety_wit_6.
Proof.
  pre_process.
  entailer!.
  - lia.
  - lia.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  - lia.
  - lia.
  - unfold factorial, factorial_fuel; simpl; lia.
  - unfold bfact_coq, bfact_fuel; simpl; lia.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  - subst bi fi.
    replace (i + 1 - 1) with i by lia.
    assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
    { lia. }
    destruct Hcases as [C1 | [C2 | [C3 | [C4 | [C5 | [C6 | [C7 | C8]]]]]]];
      subst i; unfold bfact_coq, bfact_fuel, factorial, factorial_fuel; simpl; lia.
  - subst fi.
    replace (i + 1 - 1) with i by lia.
    assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
    { lia. }
    destruct Hcases as [C1 | [C2 | [C3 | [C4 | [C5 | [C6 | [C7 | C8]]]]]]];
      subst i; unfold factorial, factorial_fuel; simpl; lia.
Qed.

Lemma proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.
Proof.
  pre_process.
  entailer!.
  subst bi.
  assert (i = n_pre + 1) by lia.
  subst i.
  unfold problem_139_spec.
  simpl.
  reflexivity.
Qed.
