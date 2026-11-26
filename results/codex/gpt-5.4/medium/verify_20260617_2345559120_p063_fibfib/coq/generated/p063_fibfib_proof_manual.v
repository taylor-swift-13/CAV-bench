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
From SimpleC.EE.CAV.verify_20260617_2345559120_p063_fibfib Require Import p063_fibfib_goal.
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
  entailer!.
  all: pose proof (H2 i) as Hi_range.
  all: assert (3 <= i <= n_pre) by lia.
  all: specialize (Hi_range H8).
  all: rewrite H5, H6, H7.
  all: lia.
Qed.

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  entailer!.
  all: pose proof (H2 i) as Hi_range.
  all: assert (3 <= i <= n_pre) by lia.
  all: specialize (Hi_range H8).
  all: rewrite H5, H6.
  all: lia.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_3 : p063_fibfib_entail_wit_3.
Proof.
  pre_process.
  sep_apply store_int_undef_store_int.
  entailer!.
  - replace (i + 1 - 1) with i by lia.
    rewrite fibfib_step by lia.
    rewrite H5, H6, H7.
    lia.
  - replace (i + 1 - 2) with (i - 1) by lia.
    rewrite H7.
    reflexivity.
  - replace (i + 1 - 3) with (i - 2) by lia.
    rewrite H6.
    reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  entailer!.
  assert (i = n_pre + 1) by lia.
  subst i.
  apply problem_63_spec_of_fibfib.
  - lia.
  - replace (n_pre + 1 - 1) with n_pre in H8 by lia.
    exact H8.
Qed.

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  entailer!.
  subst n_pre.
  apply problem_63_spec_base_2.
Qed.

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  entailer!.
  subst n_pre.
  apply problem_63_spec_base_1.
Qed.

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  entailer!.
  subst n_pre.
  apply problem_63_spec_base_0.
Qed.
