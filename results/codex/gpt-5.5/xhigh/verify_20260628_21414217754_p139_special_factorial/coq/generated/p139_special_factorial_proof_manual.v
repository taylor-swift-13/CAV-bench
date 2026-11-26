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
From SimpleC.EE.CAV.verify_20260628_21414217754_p139_special_factorial Require Import p139_special_factorial_goal.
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
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      subst fact bfact;
      assert (i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/
              i = 5 \/ i = 6 \/ i = 7 \/ i = 8) as Hi by lia;
      repeat (destruct Hi as [->|Hi];
              [unfold factorial, bfact_coq in *; simpl in *; lia|]);
      subst i;
      unfold factorial, bfact_coq in *; simpl in *; lia.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_3 : p139_special_factorial_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      subst fact bfact;
      assert (i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/
              i = 5 \/ i = 6 \/ i = 7 \/ i = 8) as Hi by lia;
      repeat (destruct Hi as [->|Hi];
              [unfold factorial, bfact_coq in *; simpl in *; lia|]);
      subst i;
      unfold factorial, bfact_coq in *; simpl in *; lia.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_4 : p139_special_factorial_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      replace ((i + 1) - 1) with i by lia; assumption.
Qed.

Lemma proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    dump_pre_spatial.
    unfold problem_139_spec.
    replace n_pre with (i - 1) by lia.
    assumption.
Qed.
