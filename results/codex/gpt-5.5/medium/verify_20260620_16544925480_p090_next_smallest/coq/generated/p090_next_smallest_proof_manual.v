Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260620_16544925480_p090_next_smallest Require Import p090_next_smallest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p090_next_smallest.
Local Open Scope sac.

Lemma proof_of_p090_next_smallest_entail_wit_1 : p090_next_smallest_entail_wit_1.
Proof.
  pre_process_default.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      subst lst_size_pre.
      unfold problem_90_spec.
      left; split; [reflexivity |].
      destruct input_l as [| a [| b t]]; simpl in H.
      { intros (x & y & Hx & Hy & Hneq). inversion Hx. }
      { intros (x & y & Hx & Hy & Hneq).
        simpl in Hx, Hy.
        destruct Hx as [Hx | []]; destruct Hy as [Hy | []].
        subst; contradiction. }
      { exfalso.
        repeat rewrite Zlength_cons in H.
        rewrite Zlength_correct in H.
        simpl in H.
        lia. }
    + dump_pre_spatial.
      assumption.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_2 : p090_next_smallest_entail_wit_2.
Proof.
  pre_process_default.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.full_to_seg lst_pre lst_size_pre input_l).
    cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_3 : p090_next_smallest_entail_wit_3.
Proof.
  pre_process.
  assert (Hsame : sorted_full_l = sorted_l_2).
  {
    rewrite <- H1.
    rewrite sublist_self by lia.
    reflexivity.
  }
  subst sorted_full_l.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + unfold next_smallest_sorted_bridge.
      assert (Hsorted : Sorted Z.le sorted_l_2).
      {
        unfold sorted_int_list_by in H2.
        simpl in H2.
        exact H2.
      }
      assert (Hnth_in : forall j,
        0 <= j < Zlength sorted_l_2 ->
        In (Znth j sorted_l_2 0) sorted_l_2).
      {
        intros j Hj.
        unfold Znth.
        apply nth_In.
        rewrite Zlength_correct in Hj.
        lia.
      }
      assert (Hsorted_le : forall j k,
        0 <= j /\ j <= k /\ k < Zlength sorted_l_2 ->
        Znth j sorted_l_2 0 <= Znth k sorted_l_2 0).
      {
        assert (Hnat : forall l,
          StronglySorted Z.le l ->
          forall (n m : nat), (n <= m)%nat -> (m < length l)%nat -> nth n l 0 <= nth m l 0).
        {
          intros l Hss.
          induction Hss as [| a l Hss IH Hall]; intros n m Hnm Hm.
          - simpl in Hm; lia.
          - destruct n as [| n], m as [| m]; simpl in *; try lia.
            + apply Forall_forall with (x := nth m l 0) in Hall.
              * exact Hall.
              * apply nth_In; lia.
            + apply IH; lia.
        }
        intros j k Hjk.
        unfold Znth.
        apply Hnat.
        - apply Sorted_StronglySorted.
          + intros x y z Hxy Hyz; eapply Z.le_trans; eauto.
          + exact Hsorted.
        - lia.
        - rewrite Zlength_correct in Hjk.
          lia.
      }
      assert (Hprefix_eq : forall bound k,
        no_distinct_prefix bound sorted_l_2 ->
        0 <= k < bound ->
        Znth k sorted_l_2 0 = Znth 0 sorted_l_2 0).
      {
        intros bound k Hpref Hk.
        assert (Hnat : forall n,
          Z.of_nat n < bound ->
          Znth (Z.of_nat n) sorted_l_2 0 = Znth 0 sorted_l_2 0).
        {
          induction n as [| n IH]; intros Hn.
          - reflexivity.
          - assert (1 <= Z.of_nat (S n) < bound) by lia.
            specialize (Hpref (Z.of_nat (S n)) H10).
            rewrite Hpref.
            replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
            apply IH.
            lia.
        }
        replace k with (Z.of_nat (Z.to_nat k)) by lia.
        apply Hnat.
        lia.
      }
      split.
      * intros i Hi Hprefix Hdiff.
        unfold problem_90_spec.
        right.
        exists (Znth 0 sorted_l_2 0).
        repeat split.
        -- apply (Permutation_in _ (Permutation_sym H3)).
           apply Hnth_in.
           lia.
        -- intros x Hx.
           apply (Permutation_in _ H3) in Hx.
           destruct (In_nth sorted_l_2 x 0 Hx) as [n [Hn Hnth]].
           rewrite <- Hnth.
           replace (nth n sorted_l_2 0) with (Znth (Z.of_nat n) sorted_l_2 0)
             by (unfold Znth; rewrite Nat2Z.id; reflexivity).
           apply Hsorted_le.
           rewrite Zlength_correct.
           lia.
        -- apply (Permutation_in _ (Permutation_sym H3)).
           apply Hnth_in.
           lia.
        -- assert (Znth (i - 1) sorted_l_2 0 = Znth 0 sorted_l_2 0).
           { apply (Hprefix_eq i (i - 1) Hprefix); lia. }
           assert (Znth (i - 1) sorted_l_2 0 <= Znth i sorted_l_2 0).
           { apply Hsorted_le. lia. }
           lia.
        -- intros y Hy Hygt.
           apply (Permutation_in _ H3) in Hy.
           destruct (In_nth sorted_l_2 y 0 Hy) as [n [Hn Hnth]].
           rewrite <- Hnth.
           rewrite <- Hnth in Hygt.
           destruct (Z_lt_ge_dec (Z.of_nat n) i) as [Hni | Hni].
           ++ exfalso.
              assert (Hprefix_n : Znth (Z.of_nat n) sorted_l_2 0 = Znth 0 sorted_l_2 0).
              { apply (Hprefix_eq i (Z.of_nat n) Hprefix); lia. }
              unfold Znth in Hprefix_n.
              rewrite Nat2Z.id in Hprefix_n.
              unfold Znth in Hygt.
              rewrite Hprefix_n in Hygt.
              lia.
           ++ replace (nth n sorted_l_2 0) with (Znth (Z.of_nat n) sorted_l_2 0)
                by (unfold Znth; rewrite Nat2Z.id; reflexivity).
              apply Hsorted_le.
              rewrite Zlength_correct.
              lia.
      * intros Hprefix.
        unfold problem_90_spec.
        left; split; [reflexivity |].
        intros (x & y & Hx & Hy & Hneq).
        apply (Permutation_in _ H3) in Hx.
        apply (Permutation_in _ H3) in Hy.
        destruct (In_nth sorted_l_2 x 0 Hx) as [nx [Hnx Hnthx]].
        destruct (In_nth sorted_l_2 y 0 Hy) as [ny [Hny Hnthy]].
        rewrite <- Hnthx, <- Hnthy in Hneq.
        assert (Hnx_eq : Znth (Z.of_nat nx) sorted_l_2 0 = Znth 0 sorted_l_2 0).
        { apply (Hprefix_eq lst_size_pre (Z.of_nat nx) Hprefix); rewrite H, Zlength_correct; lia. }
        assert (Hny_eq : Znth (Z.of_nat ny) sorted_l_2 0 = Znth 0 sorted_l_2 0).
        { apply (Hprefix_eq lst_size_pre (Z.of_nat ny) Hprefix); rewrite H, Zlength_correct; lia. }
        unfold Znth in Hnx_eq, Hny_eq.
        rewrite !Nat2Z.id in Hnx_eq, Hny_eq.
        congruence.
    + unfold no_distinct_prefix.
      intros k Hk; lia.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_5 : p090_next_smallest_entail_wit_5.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    destruct H8 as [Hbridge _].
    apply Hbridge; auto; lia.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_6 : p090_next_smallest_entail_wit_6.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold no_distinct_prefix in *.
    intros k Hk.
    destruct (Z.eq_dec k i).
    + subst; assumption.
    + apply H9; lia.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_8 : p090_next_smallest_entail_wit_8.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + replace lst_size_pre with i by lia.
      assumption.
    + destruct H7 as [_ Hbridge].
      apply Hbridge.
      replace lst_size_pre with i by lia.
      assumption.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.
