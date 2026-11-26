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
From SimpleC.EE.CAV.verify_20260708_17442410406_p108_count_nums Require Import p108_count_nums_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p108_count_nums.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  unfold abs_return_wit_1.
  intros x_pre.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  unfold abs_return_wit_2.
  intros x_pre.
  pre_process.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_4 : p108_count_nums_safety_wit_4.
Proof.
  pre_process.
  andp_cancel.
  - unfold count_nums_prefix in H4.
    destruct H4 as [[Hi1 Hi2] Hnum].
    rewrite Hnum.
    unfold count_nums_impl.
    pose proof (Zle_0_nat (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)))).
    lia.
  - unfold count_nums_prefix in H4.
    destruct H4 as [[Hi1 Hi2] Hnum].
    rewrite Hnum.
    unfold count_nums_impl.
    pose proof (filter_length (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)).
    pose proof (Zlength_sublist0 i input_l) as Hlen.
    assert (Zlength (sublist 0 i input_l) = i) as Hleni by (apply Hlen; lia).
    rewrite Zlength_correct in Hleni.
    assert (Z.of_nat (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l))) <= i) by
      (apply Znat.Nat2Z.inj_le; rewrite Hleni; rewrite Zlength_correct; lia).
    lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
  pre_process.
  andp_cancel.
  - assert (0 <= w0 mod 10 < 10) by (apply Z_mod_lt; lia).
    lia.
  - lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Proof.
  pre_process.
  andp_cancel.
  - lia.
  - lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_15 : p108_count_nums_safety_wit_15.
Proof.
  pre_process.
  andp_cancel.
  - unfold count_nums_prefix in H4.
    destruct H4 as [[Hi1 Hi2] Hnum].
    rewrite Hnum.
    unfold count_nums_impl.
    pose proof (Zle_0_nat (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)))).
    lia.
  - unfold count_nums_prefix in H4.
    destruct H4 as [[Hi1 Hi2] Hnum].
    rewrite Hnum.
    unfold count_nums_impl.
    pose proof (filter_length (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)).
    pose proof (Zlength_sublist0 i input_l) as Hlen.
    assert (Zlength (sublist 0 i input_l) = i) as Hleni by (apply Hlen; lia).
    rewrite Zlength_correct in Hleni.
    assert (Z.of_nat (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l))) <= i) by
      (apply Znat.Nat2Z.inj_le; rewrite Hleni; rewrite Zlength_correct; lia).
    lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
  pre_process.
  split; [lia | split; [lia | split; [lia | ]]].
  unfold count_nums_prefix.
  split.
  - lia.
  - unfold count_nums_impl.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
  pre_process.
  split; [ | split; [ | split; [ | split; [ | ]]]].
  - subst. apply Z.abs_nonneg.
  - lia.
  - lia.
  - lia.
  - trivial.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_3 : p108_count_nums_entail_wit_3.
Proof.
  pre_process.
  split; [ | split; [ | split; [ | split; [ | ]]]].
  - apply Z_div_pos; lia.
  - assert (w0 mod 10 >= 0) by (apply Z_mod_pos; lia). lia.
  - lia.
  - lia.
  - trivial.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_5_1 : p108_count_nums_entail_wit_5_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_5_2 : p108_count_nums_entail_wit_5_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_5_3 : p108_count_nums_entail_wit_5_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  pre_process.
  split; [ | ].
  - unfold problem_108_spec, count_nums_prefix in *.
    destruct H4 as [[Hi1 Hi2] Hnum].
    assert (i = n_size) by lia.
    subst i.
    rewrite sublist_same in Hnum; auto.
    rewrite Hnum. reflexivity.
  - trivial.
Qed.

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
  pre_process.
Qed.
