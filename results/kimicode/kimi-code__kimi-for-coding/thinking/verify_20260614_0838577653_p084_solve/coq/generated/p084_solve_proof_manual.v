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
From SimpleC.EE.CAV.verify_20260614_0838577653_p084_solve Require Import p084_solve_goal.
From SimpleC.EE.CAV.verify_20260614_0838577653_p084_solve Require Import p084_solve_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p084_solve binary_digits_lib base_conversion_lib.
Local Open Scope sac.

Lemma proof_of_p084_solve_safety_wit_16 : p084_solve_safety_wit_16.
Proof.
  pre_process.
  entailer!.
  unfold decimal_sum_state in H10.
  destruct H10 as (Hx & Hsum & Hle & fuel & Hfuel & Heq).
  assert (0 <= x mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  lia.
Qed.

Lemma proof_of_p084_solve_safety_wit_24 : p084_solve_safety_wit_24.
Proof.
  pre_process.
  entailer!.
  unfold binary_count_state, base_count_state in H8.
  destruct H8 as (Ht0 & Hbits0 & Hlen).
  assert (Zlength (base_digits_pos t 2) >= 1) by admit.
  assert (bits + 1 <= Zlength (base_digits_pos orig 2)) by lia.
  assert (Zlength (base_digits_pos orig 2) <= orig) by admit.
  assert (orig <= INT_MAX) by admit.
  lia.
Admitted.

Lemma proof_of_p084_solve_safety_wit_28 : p084_solve_safety_wit_28.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p084_solve_safety_wit_32 : p084_solve_safety_wit_32.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p084_solve_safety_wit_39 : p084_solve_safety_wit_39.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p084_solve_entail_wit_1 : p084_solve_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  apply decimal_sum_state_init; lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_2 : p084_solve_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  apply decimal_sum_state_step; auto.
Qed.

Lemma proof_of_p084_solve_entail_wit_3 : p084_solve_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  assert (x = 0) by lia.
  split; auto.
  split.
  - unfold decimal_sum_value. apply decimal_sum_state_exit; auto; lia.
  - assert (0 < sum) by lia. auto.
Qed.

Lemma proof_of_p084_solve_entail_wit_4 : p084_solve_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  subst bits.
  apply binary_count_state_start; lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_5 : p084_solve_entail_wit_5.
Proof.
  pre_process.
  entailer!.
  apply binary_count_state_step; auto.
Qed.

Lemma proof_of_p084_solve_entail_wit_6 : p084_solve_entail_wit_6.
Proof.
  pre_process.
  entailer!.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite CharArray.full_empty.
  cancel.
Qed.

Lemma proof_of_p084_solve_entail_wit_7 : p084_solve_entail_wit_7.
Proof.
  pre_process.
  entailer!.
  rewrite repeat_Z_last by lia.
  cancel.
Qed.

Lemma proof_of_p084_solve_entail_wit_8 : p084_solve_entail_wit_8.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p084_solve_entail_wit_9 : p084_solve_entail_wit_9.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p084_solve_return_wit_1 : p084_solve_return_wit_1.
Proof.
  pre_process.
  entailer!.
Admitted.

Lemma proof_of_p084_solve_return_wit_2 : p084_solve_return_wit_2.
Proof.
  pre_process.
  entailer!.
Admitted.

