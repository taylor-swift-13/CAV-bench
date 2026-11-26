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
From SimpleC.EE.CAV.verify_20260721_17441219173_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

Lemma list_int_range_Znth_lower : forall (l : list Z) (k : Z),
  list_int_range l -> 0 <= k -> k < Zlength l -> INT_MIN <= Znth k l 0.
Proof.
  intros l k Hrange Hk1 Hk2. unfold Znth.
  rewrite Zlength_correct in Hk2.
  assert (Hknat : (Z.to_nat k < length l)%nat) by lia.
  destruct (Hrange (Z.to_nat k) Hknat) as [Hlo _]. exact Hlo.
Qed.

Lemma prefix_max_step_le :
  forall (lv : list Z) (i max : Z) (out_l_2 : list Z),
    Znth i lv 0 <= max -> 0 <= i -> i < Zlength lv ->
    (i = 0 -> max = INT_MIN) -> (0 < i -> max = Znth (i - 1) out_l_2 0) ->
    Zlength out_l_2 = i ->
    (forall k, 0 <= k /\ k < i -> prefix_max_at lv k (Znth k out_l_2 0)) ->
    list_int_range lv ->
    prefix_max_at lv i max.
Proof.
  intros lv i max out_l_2 Hbranch Hi0 Hilt Himax0 Himaxpos Hlen Hforall Hrange.
  unfold prefix_max_at. split.
  - intros j Hj. destruct (Z_lt_ge_dec j i).
    + destruct (Z_lt_ge_dec 0 i).
      * assert (Hm : max = Znth (i - 1) out_l_2 0) by (apply Himaxpos; lia).
        assert (Hki : 0 <= i - 1 /\ i - 1 < i) by (split; lia).
        assert (Hpm : prefix_max_at lv (i - 1) (Znth (i - 1) out_l_2 0))
          by (apply Hforall; exact Hki).
        unfold prefix_max_at in Hpm. destruct Hpm as [Hj'_le _].
        rewrite Hm. apply Hj'_le. lia.
      * lia.
    + assert (j = i) by lia. subst j. exact Hbranch.
  - destruct (Z_lt_ge_dec 0 i).
    + assert (Hm : max = Znth (i - 1) out_l_2 0) by (apply Himaxpos; lia).
      assert (Hki : 0 <= i - 1 /\ i - 1 < i) by (split; lia).
      assert (Hpm : prefix_max_at lv (i - 1) (Znth (i - 1) out_l_2 0))
        by (apply Hforall; exact Hki).
      unfold prefix_max_at in Hpm. destruct Hpm as [_ Hexists].
      destruct Hexists as [j_2 [[Hj2_1 Hj2_2] Hj2_3]].
      exists j_2. split; [lia | rewrite Hm; exact Hj2_3].
    + assert (Hiz : i = 0) by lia.
      assert (Hm : max = INT_MIN) by (apply Himax0; exact Hiz).
      assert (Hlo : INT_MIN <= Znth 0 lv 0).
      { apply (list_int_range_Znth_lower lv 0 Hrange); [lia | rewrite <- Hiz; exact Hilt]. }
      assert (Hle : Znth 0 lv 0 <= max) by (rewrite Hiz in Hbranch; exact Hbranch).
      assert (Heq : Znth 0 lv 0 = max) by lia.
      exists 0. split; [lia | exact Heq].
Qed.

Lemma prefix_max_step_gt :
  forall (lv : list Z) (i max : Z) (out_l_2 : list Z),
    Znth i lv 0 > max -> 0 <= i ->
    (0 < i -> max = Znth (i - 1) out_l_2 0) -> Zlength out_l_2 = i ->
    (forall k, 0 <= k /\ k < i -> prefix_max_at lv k (Znth k out_l_2 0)) ->
    prefix_max_at lv i (Znth i lv 0).
Proof.
  intros lv i max out_l_2 Hbranch Hi0 Himaxpos Hlen Hforall.
  unfold prefix_max_at. split.
  - intros j Hj. destruct (Z_lt_ge_dec j i).
    + destruct (Z_lt_ge_dec 0 i).
      * assert (Hm : max = Znth (i - 1) out_l_2 0) by (apply Himaxpos; lia).
        assert (Hki : 0 <= i - 1 /\ i - 1 < i) by (split; lia).
        assert (Hpm : prefix_max_at lv (i - 1) (Znth (i - 1) out_l_2 0))
          by (apply Hforall; exact Hki).
        unfold prefix_max_at in Hpm. destruct Hpm as [Hj'_le _].
        assert (Hle : Znth j lv 0 <= max) by (rewrite Hm; apply Hj'_le; lia).
        lia.
      * lia.
    + assert (j = i) by lia. subst j. lia.
  - exists i. split; [lia | reflexivity].
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process. Exists (@nil Z).
  prop_apply IntArray.full_Zlength. Intros_p Hlen.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre out_size_pre).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg out_pre 0 out_size_pre).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try reflexivity; try assumption;
    try (intros k [Hk1 Hk2]; exfalso; lia).
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process. Exists (out_l_2 ++ max :: nil). split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 (i + 1) (out_l_2 ++ max :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption;
    try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia);
    try (intros; lia);
    try (intros H; assert (Hi1 : i + 1 - 1 = i) by lia; rewrite Hi1;
     rewrite app_Znth2 by lia; replace (i - Zlength out_l_2) with 0 by lia; simpl; reflexivity).
    intros k [Hk1 Hk2]. destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia.
      match goal with Hinv : forall k : Z, 0 <= k /\ k < i -> _ |- _ =>
        apply (Hinv k); split; [lia | lia] end.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by lia. replace (i - Zlength out_l_2) with 0 by lia. simpl.
      apply (prefix_max_step_le lv i max out_l_2);
        [ assumption | assumption | lia | assumption
        | assumption | assumption | assumption | assumption ].
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process. Exists (out_l_2 ++ Znth i lv 0 :: nil). split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 (i + 1) (out_l_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption;
    try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia);
    try (intros; lia);
    try (intros H; assert (Hi1 : i + 1 - 1 = i) by lia; rewrite Hi1;
     rewrite app_Znth2 by lia; replace (i - Zlength out_l_2) with 0 by lia; simpl; reflexivity).
    intros k [Hk1 Hk2]. destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia.
      match goal with Hinv : forall k : Z, 0 <= k /\ k < i -> _ |- _ =>
        apply (Hinv k); split; [lia | lia] end.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by lia. replace (i - Zlength out_l_2) with 0 by lia. simpl.
      apply (prefix_max_step_gt lv i max out_l_2);
        [ assumption | assumption | assumption | assumption | assumption ].
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process. Exists out_l.
  assert (Hi : i = numbers_size_pre) by lia. rewrite Hi in *.
  assert (Hosz : out_size_pre = numbers_size_pre) by assumption. rewrite Hosz in *.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 numbers_size_pre out_l).
  replace (out_pre + 0 * sizeof ( INT )) with out_pre by lia.
  replace (numbers_size_pre - 0) with numbers_size_pre by lia.
  split_pure_spatial.
  - cancel (IntArray.full out_pre numbers_size_pre out_l).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial. unfold problem_9_spec. split.
      * lia.
      * intros i' Hi'.
        match goal with Hinv : forall k : Z, 0 <= k /\ k < numbers_size_pre -> _ |- _ =>
          apply (Hinv i') end.
        split; [lia | lia].
Qed.
