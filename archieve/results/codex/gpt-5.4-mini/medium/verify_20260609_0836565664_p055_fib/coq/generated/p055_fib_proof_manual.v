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
From SimpleC.EE.CAV.verify_20260609_0836565664_p055_fib Require Import p055_fib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p055_fib.
Local Open Scope sac.

Lemma proof_of_p055_fib_safety_wit_4 : p055_fib_safety_wit_4.
Proof.
  pre_process.
  andp_cancel.
  - subst a b.
    assert (2 <= i <= n) as Hi_n by lia.
    pose proof (H6 i Hi_n) as Hfib.
    destruct Hfib as [Hfib_lo _].
    exact Hfib_lo.
  - subst a b.
    assert (2 <= i <= n) as Hi_n by lia.
    pose proof (H6 i Hi_n) as Hfib.
    destruct Hfib as [_ Hfib_hi].
    exact Hfib_hi.
Qed.

Lemma proof_of_p055_fib_safety_wit_5 : p055_fib_safety_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof.
  pre_process.
  split_pures; try lia.
  exists 1.
  split_pures; try lia.
  cbv [fib_seq fib_seq_fuel].
  lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_2 : p055_fib_entail_wit_2.
Proof.
  pre_process.
  split_pures; try lia.
Qed.

Lemma proof_of_p055_fib_return_wit_1 : p055_fib_return_wit_1.
Proof.
  pre_process.
  split_pures; try lia.
Qed.
