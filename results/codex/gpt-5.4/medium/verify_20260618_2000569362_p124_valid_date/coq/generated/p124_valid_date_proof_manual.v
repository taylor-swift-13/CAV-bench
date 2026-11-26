Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_2000569362_p124_valid_date Require Import p124_valid_date_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p124_valid_date string_bridge.
Local Open Scope sac.

Lemma proof_of_p124_valid_date_safety_wit_18 : p124_valid_date_safety_wit_18.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 0 ltac:(lia)) as Hdig0.
    pose proof (H4 1 ltac:(lia)) as Hdig1.
    cbn in Hdig0, Hdig1.
    rewrite app_Znth1 by lia.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 0 ltac:(lia)) as Hdig0.
    pose proof (H4 1 ltac:(lia)) as Hdig1.
    cbn in Hdig0, Hdig1.
    rewrite app_Znth1 by lia.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_19 : p124_valid_date_safety_wit_19.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 1 ltac:(lia)) as Hdig1.
    cbn in Hdig1.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 1 ltac:(lia)) as Hdig1.
    cbn in Hdig1.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_20 : p124_valid_date_safety_wit_20.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 0 ltac:(lia)) as Hdig0.
    cbn in Hdig0.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 0 ltac:(lia)) as Hdig0.
    cbn in Hdig0.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_21 : p124_valid_date_safety_wit_21.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 0 ltac:(lia)) as Hdig0.
    cbn in Hdig0.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 0 ltac:(lia)) as Hdig0.
    cbn in Hdig0.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_27 : p124_valid_date_safety_wit_27.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 3 ltac:(lia)) as Hdig3.
    pose proof (H4 4 ltac:(lia)) as Hdig4.
    cbn in Hdig3, Hdig4.
    rewrite app_Znth1 by lia.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 3 ltac:(lia)) as Hdig3.
    pose proof (H4 4 ltac:(lia)) as Hdig4.
    cbn in Hdig3, Hdig4.
    rewrite app_Znth1 by lia.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_28 : p124_valid_date_safety_wit_28.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 4 ltac:(lia)) as Hdig4.
    cbn in Hdig4.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 4 ltac:(lia)) as Hdig4.
    cbn in Hdig4.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_29 : p124_valid_date_safety_wit_29.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 3 ltac:(lia)) as Hdig3.
    cbn in Hdig3.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 3 ltac:(lia)) as Hdig3.
    cbn in Hdig3.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_30 : p124_valid_date_safety_wit_30.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 3 ltac:(lia)) as Hdig3.
    cbn in Hdig3.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (i = 10) by lia.
    subst i len.
    unfold date_prefix_valid, date_char_valid, is_digit in H4.
    pose proof (H4 3 ltac:(lia)) as Hdig3.
    cbn in Hdig3.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_1 : p124_valid_date_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval len.
    cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold date_prefix_valid.
      intros k Hk.
      lia.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_1 : p124_valid_date_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H9 as [Hlt | ->].
      * apply H7. lia.
      * subst i.
        unfold date_char_valid.
        cbn.
        rewrite app_Znth1 in H by lia.
        exact H.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_2 : p124_valid_date_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H8 as [Hlt | ->].
      * apply H6. lia.
      * subst i.
        unfold date_char_valid.
        cbn.
        rewrite app_Znth1 in H by lia.
        exact H.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_3 : p124_valid_date_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H10 as [Hlt | ->].
      * apply H8. lia.
      * unfold date_char_valid, is_digit.
        destruct (Z.eqb i 2) eqn:Hi2.
        { apply Z.eqb_eq in Hi2. lia. }
        destruct (Z.eqb i 5) eqn:Hi5.
        { apply Z.eqb_eq in Hi5. lia. }
        cbn.
        rewrite app_Znth1 in H by lia.
        rewrite app_Znth1 in H0 by lia.
        split.
        -- lia.
        -- exact H.
    + dump_pre_spatial. exact H9.
Qed.
