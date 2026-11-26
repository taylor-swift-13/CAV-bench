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
From SimpleC.EE.CAV.verify_20260710_0658143957_p142_sum_squares Require Import p142_sum_squares_goal.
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
  split_pures.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H5.
    destruct H5 as [H5 _].
    specialize (H5 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H5 H9).
    destruct H5 as [_ [_ H5]].
    rewrite <- H8 in H5.
    unfold transformed_value in H5.
    rewrite H in H5.
    simpl in H5.
    lia.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H5.
    destruct H5 as [H5 _].
    specialize (H5 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H5 H9).
    destruct H5 as [_ [_ H5]].
    rewrite <- H8 in H5.
    unfold transformed_value in H5.
    rewrite H in H5.
    simpl in H5.
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H5.
    destruct H5 as [H5 _].
    specialize (H5 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H5 H9).
    destruct H5 as [H5 _].
    lia.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H5.
    destruct H5 as [H5 _].
    specialize (H5 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H5 H9).
    destruct H5 as [H5 _].
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H6.
    destruct H6 as [H6 _].
    specialize (H6 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H6 H10).
    destruct H6 as [_ [_ H6]].
    rewrite <- H9 in H6.
    unfold transformed_value in H6.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:Hrem3.
    { apply Z.eqb_eq in Hrem3. lia. }
    rewrite H in H6.
    simpl in H6.
    lia.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H6.
    destruct H6 as [H6 _].
    specialize (H6 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H6 H10).
    destruct H6 as [_ [_ H6]].
    rewrite <- H9 in H6.
    unfold transformed_value in H6.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:Hrem3.
    { apply Z.eqb_eq in Hrem3. lia. }
    rewrite H in H6.
    simpl in H6.
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H6.
    destruct H6 as [H6 _].
    specialize (H6 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H6 H10).
    destruct H6 as [_ [H6 _]].
    lia.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H6.
    destruct H6 as [H6 _].
    specialize (H6 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H6 H10).
    destruct H6 as [_ [H6 _]].
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H6.
    destruct H6 as [H6 _].
    specialize (H6 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H6 H10).
    destruct H6 as [H6 _].
    lia.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H6.
    destruct H6 as [H6 _].
    specialize (H6 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H6 H10).
    destruct H6 as [H6 _].
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_17 : p142_sum_squares_safety_wit_17.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H6.
    destruct H6 as [H6 _].
    specialize (H6 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H6 H10).
    destruct H6 as [_ [_ H6]].
    rewrite <- H9 in H6.
    unfold transformed_value in H6.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:Hrem3.
    { apply Z.eqb_eq in Hrem3. lia. }
    destruct (Z.eqb (Z.rem i 4) 0) eqn:Hrem4.
    { apply Z.eqb_eq in Hrem4. lia. }
    lia.
  - dump_pre_spatial.
    unfold sum_squares_int_range in H6.
    destruct H6 as [H6 _].
    specialize (H6 i).
    assert (0 <= i < Zlength input_l) by lia.
    specialize (H6 H10).
    destruct H6 as [_ [_ H6]].
    rewrite <- H9 in H6.
    unfold transformed_value in H6.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:Hrem3.
    { apply Z.eqb_eq in Hrem3. lia. }
    destruct (Z.eqb (Z.rem i 4) 0) eqn:Hrem4.
    { apply Z.eqb_eq in Hrem4. lia. }
    lia.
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
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    rewrite H8.
    unfold transformed_prefix_sum.
    assert (Happ :
      forall l1 l2 s,
        transformed_sum_from (l1 ++ l2) s =
        transformed_sum_from l1 s + transformed_sum_from l2 (s + Zlength l1)).
    {
      intros l1; induction l1 as [|a l1 IH]; intros l2 s; simpl.
      - change (Zlength nil) with 0.
        replace (s + 0) with s by lia.
        reflexivity.
      - rewrite IH.
        rewrite Zlength_cons.
        unfold Z.succ.
        replace (s + (Zlength l1 + 1)) with (s + 1 + Zlength l1) by lia.
        lia.
    }
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite Happ.
    assert (Hlen : Zlength (sublist 0 i input_l) = i).
    { apply Zlength_sublist0. lia. }
    rewrite Hlen.
    rewrite (sublist_single 0 i input_l) by lia.
    simpl.
    unfold transformed_value.
    rewrite H.
    simpl.
    lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    rewrite H9.
    unfold transformed_prefix_sum.
    assert (Happ :
      forall l1 l2 s,
        transformed_sum_from (l1 ++ l2) s =
        transformed_sum_from l1 s + transformed_sum_from l2 (s + Zlength l1)).
    {
      intros l1; induction l1 as [|a l1 IH]; intros l2 s; simpl.
      - change (Zlength nil) with 0.
        replace (s + 0) with s by lia.
        reflexivity.
      - rewrite IH.
        rewrite Zlength_cons.
        unfold Z.succ.
        replace (s + (Zlength l1 + 1)) with (s + 1 + Zlength l1) by lia.
        lia.
    }
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite Happ.
    assert (Hlen : Zlength (sublist 0 i input_l) = i).
    { apply Zlength_sublist0. lia. }
    rewrite Hlen.
    rewrite (sublist_single 0 i input_l) by lia.
    simpl.
    unfold transformed_value.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:Hrem3.
    { apply Z.eqb_eq in Hrem3. lia. }
    rewrite H.
    simpl.
    lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    rewrite H9.
    unfold transformed_prefix_sum.
    assert (Happ :
      forall l1 l2 s,
        transformed_sum_from (l1 ++ l2) s =
        transformed_sum_from l1 s + transformed_sum_from l2 (s + Zlength l1)).
    {
      intros l1; induction l1 as [|a l1 IH]; intros l2 s; simpl.
      - change (Zlength nil) with 0.
        replace (s + 0) with s by lia.
        reflexivity.
      - rewrite IH.
        rewrite Zlength_cons.
        unfold Z.succ.
        replace (s + (Zlength l1 + 1)) with (s + 1 + Zlength l1) by lia.
        lia.
    }
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite Happ.
    assert (Hlen : Zlength (sublist 0 i input_l) = i).
    { apply Zlength_sublist0. lia. }
    rewrite Hlen.
    rewrite (sublist_single 0 i input_l) by lia.
    simpl.
    unfold transformed_value.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:Hrem3.
    { apply Z.eqb_eq in Hrem3. lia. }
    destruct (Z.eqb (Z.rem i 4) 0) eqn:Hrem4.
    { apply Z.eqb_eq in Hrem4. lia. }
    lia.
Qed.

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - dump_pre_spatial.
    assert (i = lst_size_pre) by lia.
    subst i.
    rewrite H7.
    unfold problem_142_spec, transformed_prefix_sum.
    rewrite H2.
    rewrite sublist_self by reflexivity.
    reflexivity.
Qed.
