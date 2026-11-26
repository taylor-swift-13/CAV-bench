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
From SimpleC.EE.CAV.verify_20260710_01232132553_p124_valid_date Require Import p124_valid_date_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p124_valid_date.
Local Open Scope sac.

Lemma proof_of_p124_valid_date_safety_wit_18 : p124_valid_date_safety_wit_18.
Proof.
  pre_process.
  split_pures.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    pose proof H1 as Hpref0.
    specialize (Hpref0 0).
    assert (0 <= 0 < 10) by lia.
    specialize (Hpref0 H3).
    simpl in Hpref0.
    assert (Hd1 : 48 <= Znth 1 (app l (cons 0 nil)) 0 <= 57).
    { pose proof H1 as Hpref1.
      specialize (Hpref1 1).
      assert (0 <= 1 < 10) by lia.
      specialize (Hpref1 H4).
      simpl in Hpref1.
      exact Hpref1. }
    lia.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    pose proof H1 as Hpref0.
    specialize (Hpref0 0).
    assert (0 <= 0 < 10) by lia.
    specialize (Hpref0 H3).
    simpl in Hpref0.
    assert (Hd1 : 48 <= Znth 1 (app l (cons 0 nil)) 0 <= 57).
    { pose proof H1 as Hpref1.
      specialize (Hpref1 1).
      assert (0 <= 1 < 10) by lia.
      specialize (Hpref1 H4).
      simpl in Hpref1.
      exact Hpref1. }
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_19 : p124_valid_date_safety_wit_19.
Proof.
  pre_process.
  split_pures.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 1).
    assert (0 <= 1 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 1).
    assert (0 <= 1 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_20 : p124_valid_date_safety_wit_20.
Proof.
  pre_process.
  split_pures.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 0).
    assert (0 <= 0 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 0).
    assert (0 <= 0 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_21 : p124_valid_date_safety_wit_21.
Proof.
  pre_process.
  split_pures.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 0).
    assert (0 <= 0 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 0).
    assert (0 <= 0 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_27 : p124_valid_date_safety_wit_27.
Proof.
  pre_process.
  split_pures.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    pose proof H1 as Hpref3.
    specialize (Hpref3 3).
    assert (0 <= 3 < 10) by lia.
    specialize (Hpref3 H3).
    simpl in Hpref3.
    assert (Hd4 : 48 <= Znth 4 (app l (cons 0 nil)) 0 <= 57).
    { pose proof H1 as Hpref4.
      specialize (Hpref4 4).
      assert (0 <= 4 < 10) by lia.
      specialize (Hpref4 H4).
      simpl in Hpref4.
      exact Hpref4. }
    lia.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    pose proof H1 as Hpref3.
    specialize (Hpref3 3).
    assert (0 <= 3 < 10) by lia.
    specialize (Hpref3 H3).
    simpl in Hpref3.
    assert (Hd4 : 48 <= Znth 4 (app l (cons 0 nil)) 0 <= 57).
    { pose proof H1 as Hpref4.
      specialize (Hpref4 4).
      assert (0 <= 4 < 10) by lia.
      specialize (Hpref4 H4).
      simpl in Hpref4.
      exact Hpref4. }
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_28 : p124_valid_date_safety_wit_28.
Proof.
  pre_process.
  split_pures.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 4).
    assert (0 <= 4 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 4).
    assert (0 <= 4 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_29 : p124_valid_date_safety_wit_29.
Proof.
  pre_process.
  split_pures.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 3).
    assert (0 <= 3 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 3).
    assert (0 <= 3 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_30 : p124_valid_date_safety_wit_30.
Proof.
  pre_process.
  split_pures.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 3).
    assert (0 <= 3 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
  - 
    dump_pre_spatial.
    unfold date_prefix_valid, date_char_valid, is_digit in H1.
    specialize (H1 3).
    assert (0 <= 3 < 10) by lia.
    specialize (H1 H3).
    simpl in H1.
    lia.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_1 : p124_valid_date_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      unfold date_prefix_valid.
      intros k Hk.
      lia.
    + dump_pre_spatial.
      exact H6.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_1 : p124_valid_date_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H as [Hlt | Heq].
      * apply H7; lia.
      * subst k.
        unfold date_char_valid.
        subst i.
        simpl.
        exact H.
    + dump_pre_spatial.
      exact H8.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_2 : p124_valid_date_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H as [Hlt | Heq].
      * apply H6; lia.
      * subst k.
        unfold date_char_valid.
        subst i.
        simpl.
        exact H.
    + dump_pre_spatial.
      exact H7.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_3 : p124_valid_date_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H as [Hlt | Heq].
      * apply H8; lia.
      * subst k.
        unfold date_char_valid, is_digit.
        assert (Z.eqb i 2 = false) by (apply Z.eqb_neq; exact H2).
        assert (Z.eqb i 5 = false) by (apply Z.eqb_neq; exact H1).
        rewrite H, H0.
        lia.
    + dump_pre_spatial.
      exact H9.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_3 : p124_valid_date_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      replace i with 10 by lia.
      exact H4.
    + dump_pre_spatial.
      exact H5.
Qed.

Lemma proof_of_p124_valid_date_return_wit_1 : p124_valid_date_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_2 : p124_valid_date_return_wit_2.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_3 : p124_valid_date_return_wit_3.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_4 : p124_valid_date_return_wit_4.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_5 : p124_valid_date_return_wit_5.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_6 : p124_valid_date_return_wit_6.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_7 : p124_valid_date_return_wit_7.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_8 : p124_valid_date_return_wit_8.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_9 : p124_valid_date_return_wit_9.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_10 : p124_valid_date_return_wit_10.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_11 : p124_valid_date_return_wit_11.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_12 : p124_valid_date_return_wit_12.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_13 : p124_valid_date_return_wit_13.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_14 : p124_valid_date_return_wit_14.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_15 : p124_valid_date_return_wit_15.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_16 : p124_valid_date_return_wit_16.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_17 : p124_valid_date_return_wit_17.
Proof. Admitted. 

Lemma proof_of_p124_valid_date_return_wit_18 : p124_valid_date_return_wit_18.
Proof. Admitted. 
