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
From SimpleC.EE.CAV.verify_20260609_184301v_p139_special_factorial Require Import p139_special_factorial_goal.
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
  intros n_pre bfact fact i Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop] in Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop].
  intros Hassm.
  destruct Hassm as [[[[[[Hi_npre Hpre] Hi_lb] Hi_ub] Hfact] _] _].
  destruct Hpre as [Hn_lb Hn_ub].
  assert (Hi_range : 1 <= i <= 8) by lia.
  assert (Hi_cases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
  destruct Hi_cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ]]]]]]];
    vm_compute in Hfact; subst fact; split; lia.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Proof.
  unfold p139_special_factorial_safety_wit_5.
  intros n_pre bfact fact i Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop] in Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop].
  intros Hassm.
  destruct Hassm as [[[[[[Hi_npre Hpre] Hi_lb] Hi_ub] Hfact] Hbfact] _].
  destruct Hpre as [Hn_lb Hn_ub].
  assert (Hi_range : 1 <= i <= 8) by lia.
  assert (Hi_cases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
  destruct Hi_cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ]]]]]]];
    vm_compute in Hfact; vm_compute in Hbfact; subst fact bfact; split; lia.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_6 : p139_special_factorial_safety_wit_6.
Proof.
  unfold p139_special_factorial_safety_wit_6.
  intros n_pre bfact fact i Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop] in Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop].
  intros Hassm.
  destruct Hassm as [[[[[[Hi_npre Hpre] Hi_lb] Hi_ub] _] _] _].
  destruct Hpre as [_ Hn_ub].
  split; lia.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Proof.
  unfold p139_special_factorial_entail_wit_1.
  intros n_pre Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop] in Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop].
  intros Hassm.
  destruct Hassm as [Hpre Hemp].
  destruct Hpre as [Hn_lb Hn_ub].
  split.
  repeat split.
  lia.
  lia.
  lia.
  lia.
  exact Hemp.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Proof.
  unfold p139_special_factorial_entail_wit_2.
  intros n_pre bfact fact i Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop] in Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop].
  intros Hassm.
  destruct Hassm as [[[[[[Hi_npre Hpre] Hi_lb] Hi_ub] Hfact] Hbfact] Hemp].
  destruct Hpre as [Hn_lb Hn_ub].
  split.
  repeat split; try lia.
  assert (Hi_range1 : 1 <= i <= 8) by lia.
  assert (Hi_cases1 : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
  destruct Hi_cases1 as [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ]]]]]]];
    vm_compute in Hfact; subst fact; reflexivity.
  assert (Hi_range2 : 1 <= i <= 8) by lia.
  assert (Hi_cases2 : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
  destruct Hi_cases2 as [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ]]]]]]];
    vm_compute in Hfact; vm_compute in Hbfact; subst fact bfact; reflexivity.
  exact Hemp.
Qed.

Lemma proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.
Proof.
  unfold p139_special_factorial_return_wit_1.
  intros n_pre bfact fact i Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop] in Hm.
  cbv [naive_C_Rules.andp naive_C_Rules.coq_prop].
  intros Hassm.
  destruct Hassm as [[[[[[Hi_gt Hpre] Hi_lb] Hi_ub] _] Hbfact] Hemp].
  unfold problem_139_spec.
  split.
  split.
  exact Hpre.
  assert (i = n_pre + 1) by lia.
  subst i.
  replace (n_pre + 1 - 1) with n_pre in Hbfact by lia.
  exact Hbfact.
  exact Hemp.
Qed.
