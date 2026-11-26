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
From SimpleC.EE.CAV.proof_20260625_1740566229_p139_special_factorial Require Import p139_special_factorial_goal.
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
  - subst fact.
    assert (Hi: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    destruct Hi as [Hi | Hi].
    + subst i; vm_compute; easy.
    + destruct Hi as [Hi | Hi].
      * subst i; vm_compute; easy.
      * destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        subst i; vm_compute; easy.
  - subst fact.
    assert (Hi: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    destruct Hi as [Hi | Hi].
    + subst i; vm_compute; easy.
    + destruct Hi as [Hi | Hi].
      * subst i; vm_compute; easy.
      * destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        subst i; vm_compute; easy.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Proof.
  pre_process.
  entailer!.
  - subst fact bfact.
    assert (Hi: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    destruct Hi as [Hi | Hi].
    + subst i; vm_compute; easy.
    + destruct Hi as [Hi | Hi].
      * subst i; vm_compute; easy.
      * destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        subst i; vm_compute; easy.
  - subst fact bfact.
    assert (Hi: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    destruct Hi as [Hi | Hi].
    + subst i; vm_compute; easy.
    + destruct Hi as [Hi | Hi].
      * subst i; vm_compute; easy.
      * destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        subst i; vm_compute; easy.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  - subst fact bfact.
    assert (Hi: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    destruct Hi as [Hi | Hi].
    + subst i; vm_compute; easy.
    + destruct Hi as [Hi | Hi].
      * subst i; vm_compute; easy.
      * destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        subst i; vm_compute; easy.
  - subst fact bfact.
    assert (Hi: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
    destruct Hi as [Hi | Hi].
    + subst i; vm_compute; easy.
    + destruct Hi as [Hi | Hi].
      * subst i; vm_compute; easy.
      * destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        destruct Hi as [Hi | Hi].
        { subst i; vm_compute; easy. }
        subst i; vm_compute; easy.
Qed.

Lemma proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_139_spec.
  replace (i - 1) with n_pre in H3 by lia.
  now subst bfact.
Qed.
