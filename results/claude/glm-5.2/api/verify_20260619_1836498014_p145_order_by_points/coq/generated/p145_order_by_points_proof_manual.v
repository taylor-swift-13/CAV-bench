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
From SimpleC.EE.CAV.verify_20260619_1836498014_p145_order_by_points Require Import p145_order_by_points_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p145_order_by_points.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_safety_wit_22 : signed_digit_score_safety_wit_22.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
    assert (sum + t % 10 <= 109) by lia.
    replace (2 ^ 31 - 1) with 2147483647 by reflexivity.
    lia.
  - dump_pre_spatial.
    assert (0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
    assert (-100 <= sum + t % 10) by lia.
    replace (- (2 ^ 31)) with (-2147483648) by reflexivity.
    lia.
Qed. 

Lemma proof_of_signed_digit_score_entail_wit_1 : signed_digit_score_entail_wit_1.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_entail_wit_2 : signed_digit_score_entail_wit_2.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_entail_wit_3_1 : signed_digit_score_entail_wit_3_1.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_entail_wit_3_2 : signed_digit_score_entail_wit_3_2.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_entail_wit_4 : signed_digit_score_entail_wit_4.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_entail_wit_5_1 : signed_digit_score_entail_wit_5_1.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_entail_wit_5_2 : signed_digit_score_entail_wit_5_2.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_entail_wit_5_3 : signed_digit_score_entail_wit_5_3.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_entail_wit_6 : signed_digit_score_entail_wit_6.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_signed_digit_score_return_wit_1 : signed_digit_score_return_wit_1.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_entail_wit_1 : p145_order_by_points_entail_wit_1.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_entail_wit_2 : p145_order_by_points_entail_wit_2.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_entail_wit_3 : p145_order_by_points_entail_wit_3.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_entail_wit_4 : p145_order_by_points_entail_wit_4.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_entail_wit_5 : p145_order_by_points_entail_wit_5.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_entail_wit_6_1 : p145_order_by_points_entail_wit_6_1.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_entail_wit_6_2 : p145_order_by_points_entail_wit_6_2.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_entail_wit_7 : p145_order_by_points_entail_wit_7.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_partial_solve_wit_7_pure : p145_order_by_points_partial_solve_wit_7_pure.
Proof. pre_process; entailer!. Qed. 

Lemma proof_of_p145_order_by_points_partial_solve_wit_19_pure : p145_order_by_points_partial_solve_wit_19_pure.
Proof. pre_process; entailer!. Qed. 

