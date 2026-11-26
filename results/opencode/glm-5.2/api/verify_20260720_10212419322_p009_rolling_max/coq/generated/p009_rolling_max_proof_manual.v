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
From SimpleC.EE.CAV.verify_20260720_10212419322_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

Lemma list_int_range_Znth :
  forall lv, list_int_range lv ->
  forall j, 0 <= j < Zlength lv -> INT_MIN <= Znth j lv 0 <= INT_MAX.
Proof.
  intros lv Hlr j [Hj1 Hj2].
  unfold Znth.
  pose proof (Zlength_correct lv) as Hlc.
  assert (Hnat : (Z.to_nat j < length lv)%nat).
  { rewrite Hlc in Hj2.
    pose proof (Z2Nat.inj_lt j (Z.of_nat (length lv)) Hj1 (Nat2Z.is_nonneg (length lv))) as Hiff.
    rewrite Nat2Z.id in Hiff.
    apply (proj1 Hiff Hj2). }
  apply Hlr. exact Hnat.
Qed.

Lemma prefix_max_at_extend_le :
  forall lv i max,
    (i = 0 -> max = INT_MIN) ->
    (0 < i -> prefix_max_at lv (i-1) max) ->
    Znth i lv 0 <= max ->
    0 <= i < Zlength lv ->
    list_int_range lv ->
    prefix_max_at lv i max.
Proof.
  intros lv i max H_i_zero H_i_pos H_le [H_ige H_ilt] Hlr.
  unfold prefix_max_at.
  split.
  - intros j Hj.
    destruct (Z_lt_ge_dec j i) as [Hji | Hji].
    + destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
      * subst i. lia.
      * assert (Hi_pos : 0 < i) by lia.
        specialize (H_i_pos Hi_pos).
        destruct H_i_pos as [Hub _].
        specialize (Hub j).
        assert (Hj' : 0 <= j <= i - 1) by lia.
        specialize (Hub Hj').
        exact Hub.
    + assert (j = i) by lia.
      subst j. exact H_le.
  - destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
    + subst i.
      assert (Hmax : max = INT_MIN) by (apply H_i_zero; lia).
      pose proof (list_int_range_Znth lv Hlr 0 (conj H_ige H_ilt)) as [Hlo Hhi].
      exists 0. split; [lia |].
      rewrite Hmax in *.
      lia.
    + assert (Hi_pos : 0 < i) by lia.
      specialize (H_i_pos Hi_pos).
      destruct H_i_pos as [_ [k [Hk1 Hk2]]].
      exists k. split; [lia | exact Hk2].
Qed.

Lemma prefix_max_at_extend_gt :
  forall lv i max,
    (i = 0 -> max = INT_MIN) ->
    (0 < i -> prefix_max_at lv (i-1) max) ->
    max < Znth i lv 0 ->
    0 <= i ->
    prefix_max_at lv i (Znth i lv 0).
Proof.
  intros lv i max H_i_zero H_i_pos H_gt H_ige.
  unfold prefix_max_at.
  split.
  - intros j Hj.
    destruct (Z_lt_ge_dec j i) as [Hji | Hji].
    + destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
      * subst i. lia.
      * assert (Hi_pos : 0 < i) by lia.
        specialize (H_i_pos Hi_pos).
        destruct H_i_pos as [Hub _].
        specialize (Hub j).
        assert (Hj' : 0 <= j <= i - 1) by lia.
        specialize (Hub Hj').
        lia.
    + assert (j = i) by lia.
      subst j. lia.
  - exists i. split; [lia | reflexivity].
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  subst out_pre.
  subst out_size_pre.
  subst numbers_pre.
  subst numbers_size_pre.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out0 out_size0).
  rewrite (IntArray.seg_empty out0 0 0).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try reflexivity;
      try (intros _; reflexivity);
      try (intros H; exfalso; lia);
      try (intros j [Hj1 Hj2]; exfalso; lia).
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Exists (out_prefix_2 ++ max :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial.
    all: try lia; try assumption; try reflexivity;
         try (rewrite Zlength_app, Zlength_cons, Zlength_nil; assumption);
         try (intros H; exfalso; lia);
         try (intros _; reflexivity).
    + intros _.
      replace (i + 1 - 1) with i by lia.
      apply (prefix_max_at_extend_le lv i max);
      try assumption.
      assert (0 <= i < Zlength lv) by (rewrite Hlen; split; assumption).
      assumption.
    + intros j Hj.
      destruct (Z_lt_ge_dec j i) as [Hji | Hji].
      * rewrite app_Znth1 by lia.
        match goal with
        | H : forall j0 : Z, 0 <= j0 /\ j0 < i ->
              prefix_max_at lv j0 (Znth j0 out_prefix_2 0)
          => apply H; split; [lia | exact Hji]
        end.
      * assert (j = i) by lia. subst j.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_prefix_2) with 0 by lia.
        simpl.
        apply (prefix_max_at_extend_le lv i max);
        try assumption.
        assert (0 <= i < Zlength lv) by (rewrite Hlen; split; assumption).
        assumption.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Exists (out_prefix_2 ++ Znth i lv 0 :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial.
    all: try lia; try assumption; try reflexivity;
         try (rewrite Zlength_app, Zlength_cons, Zlength_nil; assumption);
         try (intros H; exfalso; lia);
         try (intros _; reflexivity).
    + intros _.
      replace (i + 1 - 1) with i by lia.
      apply (prefix_max_at_extend_gt lv i max);
      try assumption.
      assumption.
    + intros j Hj.
      destruct (Z_lt_ge_dec j i) as [Hji | Hji].
      * rewrite app_Znth1 by lia.
        match goal with
        | H : forall j0 : Z, 0 <= j0 /\ j0 < i ->
              prefix_max_at lv j0 (Znth j0 out_prefix_2 0)
          => apply H; split; [lia | exact Hji]
        end.
      * assert (j = i) by lia. subst j.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_prefix_2) with 0 by lia.
        simpl.
        apply (prefix_max_at_extend_gt lv i max);
        try assumption.
        assumption.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Exists out_prefix.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  match goal with
  | H : out_size0 = numbers_size0 |- _ => rewrite H
  end.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out0 0 numbers_size0 out_prefix).
  replace (out0 + 0 * sizeof ( INT )) with out0 by lia.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial.
    all: try lia; try assumption; try reflexivity.
    + unfold problem_9_spec.
      split.
      * lia.
      * intros k Hk.
        match goal with
        | H : forall j0 : Z, 0 <= j0 /\ j0 < numbers_size0 ->
              prefix_max_at lv j0 (Znth j0 out_prefix 0)
          => apply H; split; lia
        end.
Qed.
