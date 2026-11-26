Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From SimpleC.EE.CAV.verify_20260620_13543925084_p033_sort_third Require Import p033_sort_third_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p033_sort_third.
Local Open Scope sac.

Lemma proof_of_p033_sort_third_safety_wit_1 : p033_sort_third_safety_wit_1.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_2 : p033_sort_third_safety_wit_2.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_3 : p033_sort_third_safety_wit_3.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_4 : p033_sort_third_safety_wit_4.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_5 : p033_sort_third_safety_wit_5.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_6 : p033_sort_third_safety_wit_6.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_7 : p033_sort_third_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold third_count in H6.
    rewrite H6 in H0.
    assert (Hpos1 : 0 <= l_size_pre + 2) by lia.
    assert (Hpos2 : 0 < 3) by lia.
    rewrite (Z.quot_div_nonneg (l_size_pre + 2) 3 Hpos1 Hpos2) in H0.
    assert (Hmul : i * 3 <= ((l_size_pre + 2) / 3) * 3).
    {
      apply Z.mul_le_mono_nonneg_r; [lia | exact H0].
    }
    pose proof (Z.mul_div_le (l_size_pre + 2) 3 Hpos2) as Hdiv.
    lia.
  - dump_pre_spatial.
    lia.
Qed.


Lemma proof_of_p033_sort_third_safety_wit_8 : p033_sort_third_safety_wit_8.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_9 : p033_sort_third_safety_wit_9.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_10 : p033_sort_third_safety_wit_10.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_11 : p033_sort_third_safety_wit_11.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_12 : p033_sort_third_safety_wit_12.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_13 : p033_sort_third_safety_wit_13.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_14 : p033_sort_third_safety_wit_14.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_15 : p033_sort_third_safety_wit_15.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_16 : p033_sort_third_safety_wit_16.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_17 : p033_sort_third_safety_wit_17.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_18 : p033_sort_third_safety_wit_18.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_19 : p033_sort_third_safety_wit_19.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_safety_wit_20 : p033_sort_third_safety_wit_20.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_entail_wit_1 : p033_sort_third_entail_wit_1.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_entail_wit_2 : p033_sort_third_entail_wit_2.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_entail_wit_3 : p033_sort_third_entail_wit_3.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_entail_wit_4 : p033_sort_third_entail_wit_4.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_entail_wit_5 : p033_sort_third_entail_wit_5.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_entail_wit_6_1 : p033_sort_third_entail_wit_6_1.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_entail_wit_6_2 : p033_sort_third_entail_wit_6_2.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_return_wit_1 : p033_sort_third_return_wit_1.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_1 : p033_sort_third_partial_solve_wit_1.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_2_pure : p033_sort_third_partial_solve_wit_2_pure.
Proof.
  intros l_size_pre l_pre input_l retval.
  pre_process_pure.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_2 : p033_sort_third_partial_solve_wit_2.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_3_pure : p033_sort_third_partial_solve_wit_3_pure.
Proof.
  intros l_size_pre l_pre input_l retval retval_2.
  pre_process_pure.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_3 : p033_sort_third_partial_solve_wit_3.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_4 : p033_sort_third_partial_solve_wit_4.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_5 : p033_sort_third_partial_solve_wit_5.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_6_pure : p033_sort_third_partial_solve_wit_6_pure.
Proof.
  intros l_size_pre l_pre input_l third_l third_size out data third.
  pre_process_pure.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_6 : p033_sort_third_partial_solve_wit_6.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_7 : p033_sort_third_partial_solve_wit_7.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_8 : p033_sort_third_partial_solve_wit_8.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_9 : p033_sort_third_partial_solve_wit_9.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_10 : p033_sort_third_partial_solve_wit_10.
Proof.
  pre_process.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_11_pure : p033_sort_third_partial_solve_wit_11_pure.
Proof.
  intros l_size_pre l_pre input_l third data out third_size sorted_full_l sorted_third output_prefix j_val i.
  pre_process_pure.
  all: admit.
Admitted.


Lemma proof_of_p033_sort_third_partial_solve_wit_11 : p033_sort_third_partial_solve_wit_11.
Proof.
  pre_process.
  all: admit.
Admitted.

