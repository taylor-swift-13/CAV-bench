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
From SimpleC.EE.CAV.verify_20260616_1228177187_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

Load "examples/CAV/verify_20260616_1228177187_p067_fruit_distribution/p067_fruit_distribution_manual_support.v".

Lemma proof_of_p067_fruit_distribution_safety_wit_12 : p067_fruit_distribution_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold fruit_state_safe, fruit_digit_update_safe, is_digit, int_cur_mul10_bound in H11.
    destruct H11 as [_ Hsafe].
    specialize (Hsafe i).
    assert (48 <= Znth i (app l (cons 0 nil)) 0 <= 57) by lia.
    assert (0 <= i < Zlength l) by lia.
    rewrite app_Znth1 in H11 by lia.
    specialize (Hsafe H17 H11).
    destruct Hsafe as [Hneg | [Hcur_lo Hcur_hi]].
    + rewrite <- H15 in Hneg.
      lia.
    + rewrite <- H15 in Hcur_lo, Hcur_hi.
      lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_14 : p067_fruit_distribution_safety_wit_14.
Proof.
  exact support_proof_of_p067_fruit_distribution_safety_wit_14.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_74 : p067_fruit_distribution_safety_wit_74.
Proof.
  exact support_proof_of_p067_fruit_distribution_safety_wit_74.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_75 : p067_fruit_distribution_safety_wit_75.
Proof.
  exact support_proof_of_p067_fruit_distribution_safety_wit_75.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_76 : p067_fruit_distribution_safety_wit_76.
Proof.
  exact support_proof_of_p067_fruit_distribution_safety_wit_76.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_77 : p067_fruit_distribution_safety_wit_77.
Proof.
  exact support_proof_of_p067_fruit_distribution_safety_wit_77.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_1 : p067_fruit_distribution_entail_wit_1.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_1.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_1 : p067_fruit_distribution_entail_wit_2_1.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_1.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_2 : p067_fruit_distribution_entail_wit_2_2.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_2.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_3 : p067_fruit_distribution_entail_wit_2_3.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_3.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_4 : p067_fruit_distribution_entail_wit_2_4.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_4.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_5 : p067_fruit_distribution_entail_wit_2_5.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_5.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_6 : p067_fruit_distribution_entail_wit_2_6.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_6.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_7 : p067_fruit_distribution_entail_wit_2_7.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_7.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_8 : p067_fruit_distribution_entail_wit_2_8.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_8.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_9 : p067_fruit_distribution_entail_wit_2_9.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_9.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_10 : p067_fruit_distribution_entail_wit_2_10.
Proof.
  exact support_proof_of_p067_fruit_distribution_entail_wit_2_10.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_1 : p067_fruit_distribution_return_wit_1.
Proof.
  exact support_proof_of_p067_fruit_distribution_return_wit_1.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_2 : p067_fruit_distribution_return_wit_2.
Proof.
  exact support_proof_of_p067_fruit_distribution_return_wit_2.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_3 : p067_fruit_distribution_return_wit_3.
Proof.
  exact support_proof_of_p067_fruit_distribution_return_wit_3.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_4 : p067_fruit_distribution_return_wit_4.
Proof.
  exact support_proof_of_p067_fruit_distribution_return_wit_4.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_5 : p067_fruit_distribution_return_wit_5.
Proof.
  exact support_proof_of_p067_fruit_distribution_return_wit_5.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_6 : p067_fruit_distribution_return_wit_6.
Proof.
  exact support_proof_of_p067_fruit_distribution_return_wit_6.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_7 : p067_fruit_distribution_return_wit_7.
Proof.
  exact support_proof_of_p067_fruit_distribution_return_wit_7.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_8 : p067_fruit_distribution_return_wit_8.
Proof.
  exact support_proof_of_p067_fruit_distribution_return_wit_8.
Qed.
