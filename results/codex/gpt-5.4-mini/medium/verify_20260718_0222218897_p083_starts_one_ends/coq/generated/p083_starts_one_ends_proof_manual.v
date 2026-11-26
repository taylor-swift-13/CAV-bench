Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znat.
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
From SimpleC.EE.CAV.verify_20260718_0222218897_p083_starts_one_ends Require Import p083_starts_one_ends_goal.
From SimpleC.EE.CAV.verify_20260718_0222218897_p083_starts_one_ends Require Import p083_starts_one_ends_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Local Open Scope sac.

Lemma proof_of_starts_one_ends_safety_wit_1 : starts_one_ends_safety_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_2 : starts_one_ends_safety_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_3 : starts_one_ends_safety_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_4 : starts_one_ends_safety_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_5 : starts_one_ends_safety_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_6 : starts_one_ends_safety_wit_6.
Proof.
  pre_process.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_7 : starts_one_ends_safety_wit_7.
Proof.
  pre_process.
  entailer!.
  clear PreH6 PreH7 PreH8.
  lia.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_8 : starts_one_ends_safety_wit_8.
Proof.
  pre_process.
  entailer!.
  clear PreH6 PreH7 PreH8.
  lia.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_9 : starts_one_ends_safety_wit_9.
Proof.
  pre_process.
  entailer!.
  clear PreH6 PreH7 PreH8.
  lia.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_1 : starts_one_ends_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_2 : starts_one_ends_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1 : starts_one_ends_return_wit_1.
Proof.
  left.
  aggressive_pre_process.
  unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z, problem_83_pre in *.
  simpl in *.
  intros Hpre.
  right.
  split.
  - lia.
  - assert (Hi_eq : i = n_pre) by lia.
    subst i.
    assert (Hn2 : 2 <= n_pre) by lia.
    assert (Hout_nat :
      Z.to_nat (18 * (10 ^ (n_pre - 2))) = 18 * pow 10 (Z.to_nat n_pre - 2))%nat.
    {
      rewrite Nat2Z.inj_sub by lia.
      rewrite Nat2Z.inj_mul.
      2: {
        apply Nat.lt_le_incl.
        apply Nat2Z.inj_0_lt.
        lia.
      }
      2: {
        rewrite Nat2Z.inj_pow by lia.
        lia.
      }
      rewrite Nat2Z.inj_pow by lia.
      rewrite !Z2Nat.id by lia.
      f_equal.
      lia.
    }
    exact Hout_nat.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2 : starts_one_ends_return_wit_2.
Proof.
  left.
  aggressive_pre_process.
  unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z, problem_83_pre in *.
  simpl in *.
  intros Hpre.
  left.
  split.
  - lia.
  - subst.
    reflexivity.
Qed.
