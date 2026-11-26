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
From SimpleC.EE.CAV.verify_20260615_1912273287_p142_sum_squares Require Import p142_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p142_sum_squares.
Local Open Scope sac.

Lemma proof_of_p142_sum_squares_safety_wit_6 : p142_sum_squares_safety_wit_6.
Proof.
  pre_process.
  unfold sum_squares_int_range in H5.
  destruct H5 as [Hrange _].
  assert (Hi : 0 <= i < Zlength input_l) by lia.
  specialize (Hrange i Hi).
  cbn zeta in Hrange.
  destruct Hrange as [_ [_ Hbound]].
  unfold transformed_value in Hbound.
  rewrite H in Hbound.
  cbn in Hbound.
  unfold transformed_prefix_sum in H6.
  cbn in H6.
  assert (Hupper : sum + Znth i input_l 0 * Znth i input_l 0 <= INT_MAX).
  { pose proof Hbound as Hb. rewrite <- H6 in Hb. lia. }
  assert (Hlower : INT_MIN <= sum + Znth i input_l 0 * Znth i input_l 0).
  { pose proof Hbound as Hb. rewrite <- H6 in Hb. lia. }
  split_pures.
  - dump_pre_spatial. exact Hupper.
  - dump_pre_spatial. exact Hlower.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process.
  unfold sum_squares_int_range in H5.
  destruct H5 as [Hrange _].
  assert (Hi : 0 <= i < Zlength input_l) by lia.
  specialize (Hrange i Hi).
  cbn zeta in Hrange.
  destruct Hrange as [Hsqr _].
  split_pures.
  - dump_pre_spatial. exact (proj2 Hsqr).
  - dump_pre_spatial. exact (proj1 Hsqr).
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process.
  unfold sum_squares_int_range in H6.
  destruct H6 as [Hrange _].
  assert (Hi : 0 <= i < Zlength input_l) by lia.
  specialize (Hrange i Hi).
  cbn zeta in Hrange.
  destruct Hrange as [_ [_ Hbound]].
  unfold transformed_value in Hbound.
  assert (Hneq3 : (i % 3 =? 0)%Z = false) by (apply Z.eqb_neq; exact H0).
  assert (Heq4 : (i % 4 =? 0)%Z = true) by (apply Z.eqb_eq; exact H).
  rewrite Hneq3 in Hbound.
  rewrite Heq4 in Hbound.
  cbn in Hbound.
  unfold transformed_prefix_sum in H7.
  cbn in H7.
  assert (Hupper : sum + (Znth i input_l 0 * Znth i input_l 0) * Znth i input_l 0 <= INT_MAX).
  { pose proof Hbound as Hb. rewrite <- H7 in Hb. lia. }
  assert (Hlower : INT_MIN <= sum + (Znth i input_l 0 * Znth i input_l 0) * Znth i input_l 0).
  { pose proof Hbound as Hb. rewrite <- H7 in Hb. lia. }
  split_pures.
  - dump_pre_spatial. exact Hupper.
  - dump_pre_spatial. exact Hlower.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process.
  unfold sum_squares_int_range in H6.
  destruct H6 as [Hrange _].
  assert (Hi : 0 <= i < Zlength input_l) by lia.
  specialize (Hrange i Hi).
  cbn zeta in Hrange.
  destruct Hrange as [_ [Hcube _]].
  split_pures.
  - dump_pre_spatial. exact (proj2 Hcube).
  - dump_pre_spatial. exact (proj1 Hcube).
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process.
  unfold sum_squares_int_range in H6.
  destruct H6 as [Hrange _].
  assert (Hi : 0 <= i < Zlength input_l) by lia.
  specialize (Hrange i Hi).
  cbn zeta in Hrange.
  destruct Hrange as [Hsqr _].
  split_pures.
  - dump_pre_spatial. exact (proj2 Hsqr).
  - dump_pre_spatial. exact (proj1 Hsqr).
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_14 : p142_sum_squares_safety_wit_14.
Proof.
  pre_process.
  unfold sum_squares_int_range in H6.
  destruct H6 as [Hrange _].
  assert (Hi : 0 <= i < Zlength input_l) by lia.
  specialize (Hrange i Hi).
  cbn zeta in Hrange.
  destruct Hrange as [_ [_ Hbound]].
  unfold transformed_value in Hbound.
  assert (Hneq3 : (i % 3 =? 0)%Z = false) by (apply Z.eqb_neq; exact H0).
  assert (Hneq4 : (i % 4 =? 0)%Z = false) by (apply Z.eqb_neq; exact H).
  rewrite Hneq3 in Hbound.
  rewrite Hneq4 in Hbound.
  cbn in Hbound.
  unfold transformed_prefix_sum in H7.
  cbn in H7.
  assert (Hupper : sum + Znth i input_l 0 <= INT_MAX).
  { pose proof Hbound as Hb. rewrite <- H7 in Hb. lia. }
  assert (Hlower : INT_MIN <= sum + Znth i input_l 0).
  { pose proof Hbound as Hb. rewrite <- H7 in Hb. lia. }
  split_pures.
  - dump_pre_spatial. exact Hupper.
  - dump_pre_spatial. exact Hlower.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_1 : p142_sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_1 : p142_sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      assert (Happ :
        forall l start x,
          transformed_sum_from (l ++ x :: nil) start =
          transformed_sum_from l start + transformed_value (start + Zlength l) x).
      {
        intros l.
        induction l as [| a l IH]; intros start x; simpl.
        - rewrite Z.add_0_r.
          rewrite Zlength_nil.
          replace (start + 0) with start by lia.
          reflexivity.
        - rewrite IH.
          rewrite Zlength_cons.
          replace (start + (1 + Zlength l)) with (start + 1 + Zlength l) by lia.
          replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
          rewrite Z.add_assoc.
          reflexivity.
      }
      rewrite H6.
      unfold transformed_prefix_sum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single i i input_l) by lia.
      rewrite Happ.
      rewrite Zlength_sublist by lia.
      replace (0 + (i - 0)) with i by lia.
      assert (Hnth : Znth i input_l i = Znth i input_l 0).
      { apply Znth_indep. lia. }
      rewrite Hnth.
      unfold transformed_value.
      assert (Heq3 : (i % 3 =? 0)%Z = true) by (apply Z.eqb_eq; exact H).
      rewrite Heq3.
      cbn.
      reflexivity.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      assert (Happ :
        forall l start x,
          transformed_sum_from (l ++ x :: nil) start =
          transformed_sum_from l start + transformed_value (start + Zlength l) x).
      {
        intros l.
        induction l as [| a l IH]; intros start x; simpl.
        - rewrite Z.add_0_r.
          rewrite Zlength_nil.
          replace (start + 0) with start by lia.
          reflexivity.
        - rewrite IH.
          rewrite Zlength_cons.
          replace (start + (1 + Zlength l)) with (start + 1 + Zlength l) by lia.
          replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
          rewrite Z.add_assoc.
          reflexivity.
      }
      rewrite H7.
      unfold transformed_prefix_sum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single i i input_l) by lia.
      rewrite Happ.
      rewrite Zlength_sublist by lia.
      replace (0 + (i - 0)) with i by lia.
      assert (Hnth : Znth i input_l i = Znth i input_l 0).
      { apply Znth_indep. lia. }
      rewrite Hnth.
      unfold transformed_value.
      assert (Hneq3 : (i % 3 =? 0)%Z = false) by (apply Z.eqb_neq; exact H0).
      assert (Heq4 : (i % 4 =? 0)%Z = true) by (apply Z.eqb_eq; exact H).
      rewrite Hneq3.
      rewrite Heq4.
      cbn.
      reflexivity.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      assert (Happ :
        forall l start x,
          transformed_sum_from (l ++ x :: nil) start =
          transformed_sum_from l start + transformed_value (start + Zlength l) x).
      {
        intros l.
        induction l as [| a l IH]; intros start x; simpl.
        - rewrite Z.add_0_r.
          rewrite Zlength_nil.
          replace (start + 0) with start by lia.
          reflexivity.
        - rewrite IH.
          rewrite Zlength_cons.
          replace (start + (1 + Zlength l)) with (start + 1 + Zlength l) by lia.
          replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
          rewrite Z.add_assoc.
          reflexivity.
      }
      rewrite H7.
      unfold transformed_prefix_sum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single i i input_l) by lia.
      rewrite Happ.
      rewrite Zlength_sublist by lia.
      replace (0 + (i - 0)) with i by lia.
      assert (Hnth : Znth i input_l i = Znth i input_l 0).
      { apply Znth_indep. lia. }
      rewrite Hnth.
      unfold transformed_value.
      assert (Hneq3 : (i % 3 =? 0)%Z = false) by (apply Z.eqb_neq; exact H0).
      assert (Hneq4 : (i % 4 =? 0)%Z = false) by (apply Z.eqb_neq; exact H).
      rewrite Hneq3.
      rewrite Hneq4.
      cbn.
      reflexivity.
Qed.

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_142_spec.
    assert (Hi : i = lst_size_pre) by lia.
    subst i.
    rewrite H5.
    unfold transformed_prefix_sum.
    rewrite H2.
    unfold sublist.
    simpl.
    rewrite firstn_all2 by (rewrite Zlength_correct; lia).
    reflexivity.
Qed.
