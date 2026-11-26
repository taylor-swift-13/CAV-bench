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
From SimpleC.EE.CAV.verify_20260617_23175414634_p055_fib Require Import p055_fib_goal.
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
  unfold p055_fib_safety_wit_4.
  intros.
  entailer!.
  all: subst a b c;
    unfold fib_step_int_range in H3;
    specialize (H3 i);
    assert (Hrange : 2 <= i <= n_pre) by lia;
    specialize (H3 Hrange);
    lia.
Qed.

Lemma proof_of_p055_fib_safety_wit_5 : p055_fib_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - entailer!. rewrite H5, H6. rewrite fib_seq_0, fib_seq_1. lia.
  - entailer!. rewrite H5, H6. rewrite fib_seq_0, fib_seq_1. lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof.
  unfold p055_fib_entail_wit_1.
  intros.
  Left.
  entailer!.
Qed.

Lemma proof_of_p055_fib_entail_wit_2_1 : p055_fib_entail_wit_2_1.
Proof.
  unfold p055_fib_entail_wit_2_1.
  intros.
  Right.
  Exists (a + b).
  entailer!.
  - subst a b c_2.
    replace (((i + 1) - 1)) with i by lia.
    rewrite <- fib_seq_step by lia.
    lia.
  - subst a b c_2.
    replace (((i + 1) - 1)) with i by lia.
    rewrite <- fib_seq_step by lia.
    lia.
  - subst a b c_2.
    replace (((i + 1) - 2)) with (i - 1) by lia.
    lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_2_2 : p055_fib_entail_wit_2_2.
Proof.
  unfold p055_fib_entail_wit_2_2.
  intros.
  Right.
  Exists (a + b).
  entailer!.
  - rewrite H5, H6.
    replace (((i + 1) - 1)) with 2 by lia.
    rewrite fib_seq_step by lia.
    rewrite fib_seq_0, fib_seq_1.
    lia.
  - rewrite H5, H6.
    replace (((i + 1) - 1)) with 2 by lia.
    rewrite fib_seq_step by lia.
    rewrite fib_seq_0, fib_seq_1.
    lia.
  - rewrite H6.
    replace (((i + 1) - 2)) with 1 by lia.
    rewrite fib_seq_1.
    lia.
Qed.

Lemma proof_of_p055_fib_return_wit_1 : p055_fib_return_wit_1.
Proof.
  unfold p055_fib_return_wit_1.
  intros.
  entailer!.
  subst b i a.
  apply problem_55_spec_of_fib_seq; lia.
Qed.

Lemma proof_of_p055_fib_return_wit_2 : p055_fib_return_wit_2.
Proof.
  unfold p055_fib_return_wit_2.
  intros.
  entailer!.
  subst a b c.
  assert (i = n_pre + 1) by lia.
  subst i.
  apply problem_55_spec_of_fib_seq; try lia.
  replace (n_pre + 1 - 1) with n_pre by lia.
  reflexivity.
Qed.
