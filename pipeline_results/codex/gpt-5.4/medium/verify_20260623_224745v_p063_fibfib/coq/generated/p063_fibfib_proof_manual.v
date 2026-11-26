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
From SimpleC.EE.CAV.verify_20260623_224745v_p063_fibfib Require Import p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p063_fibfib.
Local Open Scope sac.

Lemma proof_of_p063_fibfib_safety_wit_11 : p063_fibfib_safety_wit_11.
Proof.
  pre_process.
  subst a b c.
  set (k := i - 3).
  assert (Hk : 0 <= k <= 35) by (unfold k; lia).
  replace i with (k + 3) by (unfold k; lia).
  assert (Hcases : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30 \/ k = 31 \/ k = 32 \/ k = 33 \/ k = 34 \/ k = 35) by lia.
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|->]; native_compute; lia.
Qed.

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  subst a b c.
  set (k := i - 3).
  assert (Hk : 0 <= k <= 35) by (unfold k; lia).
  replace i with (k + 3) by (unfold k; lia).
  assert (Hcases : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30 \/ k = 31 \/ k = 32 \/ k = 33 \/ k = 34 \/ k = 35) by lia.
  destruct Hcases as [->|Hcases]; [native_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|Hcases]; [vm_compute; lia|].
  destruct Hcases as [->|->]; native_compute; lia.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst a b c.
    set (k := i - 3).
    assert (Hk : 0 <= k <= 35) by (unfold k; lia).
    replace i with (k + 3) by (unfold k; lia).
    assert (Hcases : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30 \/ k = 31 \/ k = 32 \/ k = 33 \/ k = 34 \/ k = 35) by lia.
    destruct Hcases as [->|Hcases]; [native_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|Hcases]; [vm_compute; lia|].
    destruct Hcases as [->|->]; native_compute; lia.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst c.
    assert (Hi : i = n_pre + 1) by lia.
    rewrite Hi.
    replace (n_pre + 1 - 1) with n_pre by lia.
    reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst n_pre.
    native_compute.
    reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst n_pre.
    native_compute.
    reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst n_pre.
    native_compute.
    reflexivity.
Qed.
