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
From SimpleC.EE.CAV.verify_20260609_18581021757_p116_sort_array Require Import p116_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p116_sort_array.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof. pre_process. Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_safety_wit_14 : p116_sort_array_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct H0 as [Hxi [Hn [Hb Hfuel]]].
    assert (Hrem : 0 <= n % 2 < 2) by (apply Z.rem_bound_pos; lia).
    lia.
  - dump_pre_spatial.
    destruct H0 as [Hxi [Hn [Hb Hfuel]]].
    assert (Hrem : 0 <= n % 2 < 2) by (apply Z.rem_bound_pos; lia).
    assert (Hsum : 0 <= b + n % 2) by (apply Z.add_nonneg_nonneg; [lia | apply Z.rem_nonneg; lia]).
    lia.
Qed. 

Lemma proof_of_p116_sort_array_entail_wit_1 : p116_sort_array_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial; [cancel | dump_pre_spatial; lia].
Qed. 

Lemma proof_of_p116_sort_array_entail_wit_2 : p116_sort_array_entail_wit_2.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_3 : p116_sort_array_entail_wit_3.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_4 : p116_sort_array_entail_wit_4.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_5 : p116_sort_array_entail_wit_5.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_6 : p116_sort_array_entail_wit_6.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_8 : p116_sort_array_entail_wit_8.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_9 : p116_sort_array_entail_wit_9.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_10 : p116_sort_array_entail_wit_10.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_11 : p116_sort_array_entail_wit_11.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_12 : p116_sort_array_entail_wit_12.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_13_1 : p116_sort_array_entail_wit_13_1.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_13_2 : p116_sort_array_entail_wit_13_2.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_13_3 : p116_sort_array_entail_wit_13_3.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_13_4 : p116_sort_array_entail_wit_13_4.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_entail_wit_14 : p116_sort_array_entail_wit_14.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_return_wit_1 : p116_sort_array_return_wit_1.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_partial_solve_wit_5_pure : p116_sort_array_partial_solve_wit_5_pure.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_partial_solve_wit_7_pure : p116_sort_array_partial_solve_wit_7_pure.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_partial_solve_wit_31_pure : p116_sort_array_partial_solve_wit_31_pure.
Proof. pre_process. Qed. 
