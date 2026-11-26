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
From SimpleC.EE.CAV.verify_20260714_22280427590_p083_starts_one_ends Require Import p083_starts_one_ends_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Local Open Scope sac.

Lemma proof_of_starts_one_ends_safety_wit_8 : starts_one_ends_safety_wit_8.
Proof.
  left.
  pre_process.
  entailer!.
  subst out.
  assert (Hi : i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
  destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
    vm_compute; easy.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_2 : starts_one_ends_entail_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  subst out.
  replace (i + 1 - 2) with (Z.succ (i - 2)) by lia.
  rewrite Z.pow_succ_r by lia.
  nia.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1 : starts_one_ends_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_83_spec_z, problem_83_spec.
  assert (i = n_pre) by lia.
  subst i.
  intros _.
  right.
  split.
  - change (Z.to_nat 1 < Z.to_nat n_pre)%nat.
    apply (proj1 (Z2Nat.inj_lt 1 n_pre ltac:(lia) ltac:(lia))).
    lia.
  - subst out.
    rewrite (Z2Nat.inj_mul 18 (10 ^ (n_pre - 2))) by
      (try lia; apply Z.pow_nonneg; lia).
    rewrite Z2Nat.inj_pow by lia.
    rewrite Z2Nat.inj_sub by lia.
    reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2 : starts_one_ends_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_83_spec_z, problem_83_spec.
  subst n_pre.
  intros _.
  left.
  vm_compute; auto.
Qed.
