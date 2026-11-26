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
From SimpleC.EE.CAV.verify_20260618_21275013577_p145_order_by_points Require Import p145_order_by_points_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p145_order_by_points.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof. Admitted. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_safety_wit_14 : signed_digit_score_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold highest_power10_state in H8.
    destruct H8 as [_ [[Ht_lo Ht_hi] [[Hp_lo Hp_hi] [_ _]]]].
    lia.
  - dump_pre_spatial.
    unfold highest_power10_state in H8.
    destruct H8 as [_ [[Ht_lo Ht_hi] [[Hp_lo Hp_hi] [_ _]]]].
    lia.
Qed.

Lemma proof_of_signed_digit_score_safety_wit_16 : signed_digit_score_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold highest_power10_state in H8.
    destruct H8 as [_ [[Ht_lo Ht_hi] [[Hp_lo Hp_hi] [_ _]]]].
    lia.
  - dump_pre_spatial.
    unfold highest_power10_state in H8.
    destruct H8 as [_ [[Ht_lo Ht_hi] [[Hp_lo Hp_hi] [_ _]]]].
    lia.
Qed.

Lemma proof_of_signed_digit_score_safety_wit_18 : signed_digit_score_safety_wit_18.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold highest_power10_state in H8.
    destruct H8 as [_ [[Ht_lo Ht_hi] [[Hp_lo Hp_hi] [_ _]]]].
    lia.
  - dump_pre_spatial.
    unfold highest_power10_state in H8.
    destruct H8 as [_ [[Ht_lo Ht_hi] [[Hp_lo Hp_hi] [_ _]]]].
    lia.
Qed.

Lemma proof_of_signed_digit_score_safety_wit_22 : signed_digit_score_safety_wit_22.
Proof.
  pre_process.
  assert (0 <= (t mod 10) < 10) by (apply Z.mod_pos_bound; lia).
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_1 : signed_digit_score_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_2 : signed_digit_score_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_4_1 : signed_digit_score_entail_wit_4_1.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_4_2 : signed_digit_score_entail_wit_4_2.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_5 : signed_digit_score_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_7_1 : signed_digit_score_entail_wit_7_1.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_7_2 : signed_digit_score_entail_wit_7_2.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_7_3 : signed_digit_score_entail_wit_7_3.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_9 : signed_digit_score_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_return_wit_1 : signed_digit_score_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_1 : p145_order_by_points_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_2 : p145_order_by_points_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_3 : p145_order_by_points_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_4 : p145_order_by_points_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_5 : p145_order_by_points_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_6 : p145_order_by_points_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_7_1 : p145_order_by_points_entail_wit_7_1.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_7_2 : p145_order_by_points_entail_wit_7_2.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_return_wit_1 : p145_order_by_points_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_partial_solve_wit_7_pure : p145_order_by_points_partial_solve_wit_7_pure.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_partial_solve_wit_19_pure : p145_order_by_points_partial_solve_wit_19_pure.
Proof. Admitted. 
