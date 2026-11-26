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
From SimpleC.EE.CAV.proof_20260623_220005739_p046_fib4 Require Import p046_fib4_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p046_fib4.
Local Open Scope sac.

Lemma proof_of_p046_fib4_safety_wit_14 : p046_fib4_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (H4 i) as Hrange.
    assert (4 <= i <= n_pre) by lia.
    specialize (Hrange H9).
    destruct Hrange as [_ [_ Hsum]].
    rewrite H5, H6, H7, H8.
    lia.
  - dump_pre_spatial.
    pose proof (H4 i) as Hrange.
    assert (4 <= i <= n_pre) by lia.
    specialize (Hrange H9).
    destruct Hrange as [_ [_ Hsum]].
    rewrite H5, H6, H7, H8.
    lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_15 : p046_fib4_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (H4 i) as Hrange.
    assert (4 <= i <= n_pre) by lia.
    specialize (Hrange H9).
    destruct Hrange as [_ [Hsum _]].
    rewrite H5, H6, H7.
    lia.
  - dump_pre_spatial.
    pose proof (H4 i) as Hrange.
    assert (4 <= i <= n_pre) by lia.
    specialize (Hrange H9).
    destruct Hrange as [_ [Hsum _]].
    rewrite H5, H6, H7.
    lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_16 : p046_fib4_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (H4 i) as Hrange.
    assert (4 <= i <= n_pre) by lia.
    specialize (Hrange H9).
    destruct Hrange as [Hsum _].
    rewrite H5, H6.
    lia.
  - dump_pre_spatial.
    pose proof (H4 i) as Hrange.
    assert (4 <= i <= n_pre) by lia.
    specialize (Hrange H9).
    destruct Hrange as [Hsum _].
    rewrite H5, H6.
    lia.
Qed.

Lemma proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Proof. Admitted.

Lemma proof_of_p046_fib4_return_wit_1 : p046_fib4_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - unfold problem_46_spec.
    dump_pre_spatial.
    split.
    + lia.
    + assert (i = n_pre + 1) by lia.
      rewrite H8.
      unfold fib4.
      replace (i - 1) with n_pre by lia.
      reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Proof. Admitted.

Lemma proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Proof. Admitted.

Lemma proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Proof. Admitted.

Lemma proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.
Proof. Admitted.
