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
From SimpleC.EE.CAV.verify_20260609_19144631245_p116_sort_array Require Import p116_sort_array_goal.
Import p116_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p116_sort_array.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p116_sort_array_safety_wit_14 : p116_sort_array_safety_wit_14.
Proof.
  pre_process.
  unfold bit_count_state_at_116, bit_count_state_116 in H0.
  destruct H0 as [Hx [Hn [Hb [fuel [Hfuel Hloop]]]]].
  remember (n mod 2) as k eqn:Hk.
  assert (Hk2 : 0 <= k < 2) by (subst k; apply Z.mod_pos_bound; lia).
  assert (Hnm : 0 <= n mod 2 < 2) by (apply Z.mod_pos_bound; lia).
  destruct Hnm as [Hnm0 Hnm1].
  split_pures.
  all: entailer!.
  - 
    rewrite Z.lt_le_pred in Hnm1.
    change (n mod 2 <= 1) in Hnm1.
    apply Z.le_trans with (m := b + 1).
    + apply Z.add_le_mono_l.
      rewrite Z.rem_mod_nonneg by lia.
      exact Hnm1.
    + lia.
  - apply Z.le_trans with (m := 0).
    + lia.
    + apply Z.add_nonneg_nonneg.
      * lia.
      * rewrite Z.rem_mod_nonneg by lia.
        exact Hnm0.
Qed. 

Lemma proof_of_p116_sort_array_entail_wit_1 : p116_sort_array_entail_wit_1.
Proof. exact proof_of_p116_sort_array_entail_wit_1. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_2 : p116_sort_array_entail_wit_2.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_2). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_3 : p116_sort_array_entail_wit_3.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_3). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_4 : p116_sort_array_entail_wit_4.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_4). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_5 : p116_sort_array_entail_wit_5.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_5). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_6 : p116_sort_array_entail_wit_6.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_6). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_8 : p116_sort_array_entail_wit_8.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_8). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_9 : p116_sort_array_entail_wit_9.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_9). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_10 : p116_sort_array_entail_wit_10.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_10). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_11 : p116_sort_array_entail_wit_11.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_11). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_12 : p116_sort_array_entail_wit_12.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_12). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_13_1 : p116_sort_array_entail_wit_13_1.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_13_1). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_13_2 : p116_sort_array_entail_wit_13_2.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_13_2). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_13_3 : p116_sort_array_entail_wit_13_3.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_13_3). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_13_4 : p116_sort_array_entail_wit_13_4.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_13_4). Qed. 

Lemma proof_of_p116_sort_array_entail_wit_14 : p116_sort_array_entail_wit_14.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_entail_wit_14). Qed. 

Lemma proof_of_p116_sort_array_return_wit_1 : p116_sort_array_return_wit_1.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_return_wit_1). Qed. 

Lemma proof_of_p116_sort_array_partial_solve_wit_5_pure : p116_sort_array_partial_solve_wit_5_pure.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_partial_solve_wit_5_pure). Qed. 

Lemma proof_of_p116_sort_array_partial_solve_wit_7_pure : p116_sort_array_partial_solve_wit_7_pure.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_partial_solve_wit_7_pure). Qed. 

Lemma proof_of_p116_sort_array_partial_solve_wit_31_pure : p116_sort_array_partial_solve_wit_31_pure.
Proof. exact (p116_sort_array_goal.proof_of_p116_sort_array_partial_solve_wit_31_pure). Qed. 
