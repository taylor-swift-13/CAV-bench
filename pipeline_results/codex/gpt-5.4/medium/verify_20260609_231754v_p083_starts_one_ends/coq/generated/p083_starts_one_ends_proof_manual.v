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
From SimpleC.EE.CAV.verify_20260609_231754v_p083_starts_one_ends Require Import p083_starts_one_ends_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Local Open Scope sac.

Lemma proof_of_p083_starts_one_ends_safety_wit_8 : p083_starts_one_ends_safety_wit_8.
Proof.
  unfold p083_starts_one_ends_safety_wit_8.
  intros.
  entailer!.
  all: unfold problem_83_pre, problem_83_spec, pow10 in *.
  all: assert (2 <= i <= 9) as Hi by lia.
  all: assert (i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) as HiCases by lia.
  all: destruct HiCases as [-> | HiCases];
    [vm_compute in H3; subst out; vm_compute; easy |].
  all: destruct HiCases as [-> | HiCases];
    [vm_compute in H3; subst out; vm_compute; easy |].
  all: destruct HiCases as [-> | HiCases];
    [vm_compute in H3; subst out; vm_compute; easy |].
  all: destruct HiCases as [-> | HiCases];
    [vm_compute in H3; subst out; vm_compute; easy |].
  all: destruct HiCases as [-> | HiCases];
    [vm_compute in H3; subst out; vm_compute; easy |].
  all: destruct HiCases as [-> | HiCases];
    [vm_compute in H3; subst out; vm_compute; easy |].
  all: destruct HiCases as [-> | HiCases];
    [vm_compute in H3; subst out; vm_compute; easy |].
  all: assert (i = 9) by tauto;
    subst i;
    vm_compute in H3; subst out; vm_compute; easy.
Qed.

Lemma proof_of_p083_starts_one_ends_entail_wit_1 : p083_starts_one_ends_entail_wit_1.
Proof.
  unfold p083_starts_one_ends_entail_wit_1.
  intros.
  entailer!.
Qed.

Lemma proof_of_p083_starts_one_ends_entail_wit_2 : p083_starts_one_ends_entail_wit_2.
Proof.
  unfold p083_starts_one_ends_entail_wit_2.
  intros.
  entailer!.
  unfold problem_83_pre, problem_83_spec, pow10 in *.
  assert (2 <= i <= 9) as Hi by lia.
  assert (i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) as HiCases by lia.
  destruct HiCases as [-> | HiCases]; [vm_compute in H3; subst out; vm_compute; easy |].
  destruct HiCases as [-> | HiCases]; [vm_compute in H3; subst out; vm_compute; easy |].
  destruct HiCases as [-> | HiCases]; [vm_compute in H3; subst out; vm_compute; easy |].
  destruct HiCases as [-> | HiCases]; [vm_compute in H3; subst out; vm_compute; easy |].
  destruct HiCases as [-> | HiCases]; [vm_compute in H3; subst out; vm_compute; easy |].
  destruct HiCases as [-> | HiCases]; [vm_compute in H3; subst out; vm_compute; easy |].
  destruct HiCases as [-> | HiCases]; [vm_compute in H3; subst out; vm_compute; easy |].
  assert (i = 9) by tauto.
  subst i.
  vm_compute in H3; subst out; vm_compute; easy.
Qed.

Lemma proof_of_p083_starts_one_ends_return_wit_1 : p083_starts_one_ends_return_wit_1.
Proof.
  unfold p083_starts_one_ends_return_wit_1.
  intros.
  entailer!.
  match goal with
  | Hge : i >= n_pre, Hle : i <= n_pre, Hspec : problem_83_spec i out |- problem_83_spec n_pre out =>
      assert (i = n_pre) by lia;
      subst;
      exact Hspec
  end.
Qed.

Lemma proof_of_p083_starts_one_ends_return_wit_2 : p083_starts_one_ends_return_wit_2.
Proof.
  unfold p083_starts_one_ends_return_wit_2.
  intros.
  entailer!.
  subst n_pre.
  unfold problem_83_spec, pow10.
  vm_compute.
  easy.
Qed.

Lemma proof_of_p083_starts_one_ends_return_wit_3 : p083_starts_one_ends_return_wit_3.
Proof.
  unfold p083_starts_one_ends_return_wit_3.
  intros.
  entailer!.
  match goal with
  | Hpre : problem_83_pre n_pre |- _ =>
      unfold problem_83_pre in Hpre;
      lia
  end.
Qed.
