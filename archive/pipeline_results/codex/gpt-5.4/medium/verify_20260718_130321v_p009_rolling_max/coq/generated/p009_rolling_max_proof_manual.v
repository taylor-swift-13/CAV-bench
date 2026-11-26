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
From SimpleC.EE.CAV.verify_20260718_130321v_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre out_size_pre).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre numbers_l).
    cancel (IntArray.undef_seg out_pre 0 out_size_pre).
  - split_pures; dump_pre_spatial; try lia; compute; reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  Exists (out_l_2 ++ cons (Znth i numbers_l 0) nil).
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 (i + 1) (out_l_2 ++ cons (Znth i numbers_l 0) nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
    cancel (IntArray.full numbers_pre numbers_size_pre numbers_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial; exact PreH6.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. intros Hzero. lia.
    + dump_pre_spatial. intros _. exists i. repeat split; try lia; try reflexivity.
      intros j2 Hj2.
      destruct (Z_lt_ge_dec j2 i).
      * destruct (Z.eq_dec i 0).
        { lia. }
        assert (0 < i) by lia.
        destruct (PreH9 H) as [jw [[[Hjw0 Hjwlt] Hjweq] Hall]].
        assert (0 <= j2 < i) by lia.
        pose proof (Hall j2 H0) as Hle.
        lia.
      * assert (j2 = i) by lia. subst j2. lia.
    + dump_pre_spatial. intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        destruct (PreH10 k ltac:(lia)) as [j3 [[[Hj30 Hj3k] Heq] Hall]].
        exists j3. split.
        -- repeat split; try lia; exact Heq.
        -- intros j4 Hj4. apply Hall. lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        rewrite PreH7. replace (i - i) with 0 by lia. simpl.
        exists i. split.
        -- repeat split; try lia; reflexivity.
        -- intros j4 Hj4.
           destruct (Z_lt_ge_dec j4 i).
           ++ destruct (Z.eq_dec i 0).
              { lia. }
              assert (0 < i) by lia.
              destruct (PreH9 H) as [jw [[[Hjw0 Hjwlt] Hjweq] Hall]].
              assert (0 <= j4 < i) by lia.
              pose proof (Hall j4 H0) as Hle.
              assert (max <= Znth i numbers_l 0) as Hmaxcur by lia.
              eapply Z.le_trans; eauto.
           ++ assert (j4 = i) by lia. subst j4. apply Z.le_refl.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  Exists (out_l_2 ++ cons max nil).
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 (i + 1) (out_l_2 ++ cons max nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
    cancel (IntArray.full numbers_pre numbers_size_pre numbers_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial; exact PreH6.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. intros Hzero. lia.
    + dump_pre_spatial. intros _.
      destruct (Z.eq_dec i 0).
      * subst i.
        exists 0. repeat split; try lia.
        -- pose proof (PreH7 0 ltac:(lia)) as [Hmin Hmax].
           rewrite PreH9 by lia.
           lia.
        -- intros j2 Hj2. assert (j2 = 0) by lia. subst j2.
           pose proof (PreH7 0 ltac:(lia)) as [Hmin Hmax].
           rewrite PreH9 by lia.
           lia.
      * assert (0 < i) by lia.
        destruct (PreH10 H) as [j [[[Hj0 Hjlt] Hjeq] Hall]].
        exists j. repeat split; try lia; try exact Hjeq.
        intros j2 Hj2. apply Hall. lia.
    + dump_pre_spatial. intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        destruct (PreH11 k ltac:(lia)) as [j3 [[[Hj30 Hj3k] Heq] Hall]].
        exists j3. split.
        -- repeat split; try lia; exact Heq.
        -- intros j4 Hj4. apply Hall. lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        rewrite PreH8. replace (i - i) with 0 by lia. simpl.
        destruct (Z.eq_dec i 0).
        -- subst i.
           exists 0. split.
           ++ repeat split; try lia.
              pose proof (PreH7 0 ltac:(lia)) as [Hmin Hmax].
              rewrite PreH9 by lia.
              lia.
           ++ intros j4 Hj4. assert (j4 = 0) by lia. subst j4.
              pose proof (PreH7 0 ltac:(lia)) as [Hmin Hmax].
              rewrite PreH9 by lia.
              lia.
        -- assert (0 < i) by lia.
           destruct (PreH10 H) as [j [[[Hj0 Hjlt] Hjeq] Hall]].
           exists j. split.
           ++ repeat split; try lia; exact Hjeq.
           ++ intros j4 Hj4.
              destruct (Z_lt_ge_dec j4 i).
              ** apply Hall. lia.
              ** assert (j4 = i) by lia. subst j4. apply Z.le_refl.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hi : i_2 = numbers_size_pre) by lia.
  subst i_2.
  rewrite Hi in *.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 numbers_size_pre out_l_2).
  replace (out_pre + 0 * sizeof(INT)) with out_pre by lia.
  replace (numbers_size_pre - 0) with numbers_size_pre by lia.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre numbers_l).
    cancel (IntArray.full out_pre out_size_pre out_l_2).
  - split_pures.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial. rewrite PreH7. lia.
    + dump_pre_spatial. intros i Hi'.
      apply PreH10. lia.
Qed.
