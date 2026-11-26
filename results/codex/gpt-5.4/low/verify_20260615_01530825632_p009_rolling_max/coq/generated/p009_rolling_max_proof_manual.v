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
From SimpleC.EE.CAV.verify_20260615_01530825632_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  Right.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre out_size_pre).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.undef_seg out_pre 0 out_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; auto).
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  Exists (prefix_out_2 ++ max :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (prefix_out_2 ++ max :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; auto).
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite H8. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by (rewrite H8; lia).
        apply H9. lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H8; lia).
        rewrite H8. replace (i - i) with 0 by lia. simpl.
        unfold prefix_max_at in H11. destruct H11 as [Hub Hex].
        unfold prefix_max_at. split.
        -- intros j Hj.
           assert (j < i \/ j = i) by lia.
           destruct H12 as [Hji | ->].
           ++ apply Hub. lia.
           ++ exact H.
        -- destruct Hex as [j [Hj1 Hj2]].
           exists j. split; lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace ((i + 1) - 1) with i by lia.
      exact H11.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  Exists (prefix_out_2 ++ max :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (prefix_out_2 ++ max :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; auto).
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite H8. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H8; lia).
      rewrite H8. replace (i - i) with 0 by lia. simpl.
      assert (Hi : i = 0) by lia. subst i.
      unfold prefix_max_at.
      split.
      * intros j Hj. lia.
      * assert (Znth 0 lv 0 = max) by (lia).
        exists 0. split; [lia|exact H12].
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace ((i + 1) - 1) with i by lia.
      assert (Hi : i = 0) by lia. subst i.
      unfold prefix_max_at.
      split.
      * intros j Hj. lia.
      * assert (Znth 0 lv 0 = max) by (lia).
        exists 0. split; [lia|exact H12].
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_3 : p009_rolling_max_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  Exists (prefix_out_2 ++ Znth i lv 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (prefix_out_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; auto).
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite H8. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k = i) by lia. subst k.
      rewrite app_Znth2 by (rewrite H8; lia).
      rewrite H8. replace (i - i) with 0 by lia. simpl.
      assert (Hi : i = 0) by lia. subst i.
      unfold prefix_max_at.
      split.
      * intros j Hj. lia.
      * exists 0. split; [lia|reflexivity].
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace ((i + 1) - 1) with i by lia.
      assert (Hi : i = 0) by lia. subst i.
      unfold prefix_max_at.
      split.
      * intros j Hj. lia.
      * exists 0. split; [lia|reflexivity].
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_4 : p009_rolling_max_entail_wit_2_4.
Proof.
  pre_process.
  Left.
  Exists (prefix_out_2 ++ Znth i lv 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (prefix_out_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; auto).
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite H8. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by (rewrite H8; lia).
        apply H9. lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H8; lia).
        rewrite H8. replace (i - i) with 0 by lia. simpl.
        unfold prefix_max_at in H11. destruct H11 as [Hub Hex].
        unfold prefix_max_at. split.
        -- intros j Hj.
           assert (j < i \/ j = i) by lia.
           destruct H12 as [Hji | ->].
           ++ specialize (Hub j). assert (Hjm : 0 <= j <= i - 1) by lia.
              specialize (Hub Hjm). lia.
           ++ lia.
        -- exists i. split; [lia|reflexivity].
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace ((i + 1) - 1) with i by lia.
      unfold prefix_max_at in H11. destruct H11 as [Hub Hex].
      unfold prefix_max_at. split.
      * intros j Hj.
        assert (j < i \/ j = i) by lia.
        destruct H12 as [Hji | ->].
        -- specialize (Hub j). assert (Hjm : 0 <= j <= i - 1) by lia.
           specialize (Hub Hjm). lia.
        -- lia.
      * exists i. split; [lia|reflexivity].
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  Exists prefix_out.
  prop_apply (IntArray.full_length numbers_pre).
  Intros_p Hlen.
  assert (Hi : i = numbers_size_pre) by lia.
  assert (HlenZ : Zlength lv = numbers_size_pre) by (rewrite Zlength_correct; exact Hlen).
  subst i.
  rewrite H0, H1, H2, H3.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 numbers_size_pre prefix_out).
  replace (out_pre + 0 * sizeof(INT)) with out_pre by lia.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.full out0 out_size0 prefix_out).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_9_spec.
      split.
      * rewrite H8. exact HlenZ.
      * intros k Hk. apply H9. lia.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_2 : p009_rolling_max_return_wit_2.
Proof.
  pre_process.
  Exists (@nil Z).
  prop_apply (IntArray.full_length numbers_pre).
  Intros_p Hlen.
  assert (Hi : i = 0) by lia.
  assert (Hn : numbers_size_pre = 0) by lia.
  assert (HlenZ : Zlength lv = 0) by (rewrite Zlength_correct; lia).
  subst i numbers_size_pre.
  rewrite H0, H1, H2, H3.
  rewrite (IntArray.seg_empty out_pre 0 0).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 0 (@nil Z)).
  replace (out_pre + 0 * sizeof(INT)) with out_pre by lia.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.full out0 out_size0 nil).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_9_spec.
      split.
      * rewrite HlenZ. reflexivity.
      * intros k Hk. lia.
Qed.
