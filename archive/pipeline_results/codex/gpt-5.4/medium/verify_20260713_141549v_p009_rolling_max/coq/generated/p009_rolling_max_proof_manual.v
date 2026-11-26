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
From SimpleC.EE.CAV.verify_20260713_141549v_p009_rolling_max Require Import p009_rolling_max_goal.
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
  entailer!.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  Exists (l_prefix_2 ++ Znth i l 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.seg out_pre 0 (i + 1) (l_prefix_2 ++ Znth i l 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures.
    + dump_pre_spatial; exact PreH3.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH6.
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite app_Znth2 by (rewrite PreH6; lia).
      rewrite PreH6.
      replace (((i + 1 - 1) - i)) with 0 by lia.
      simpl. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt|Hge].
      * specialize (PreH9 k). assert (0 <= k /\ k < i) by lia.
        specialize (PreH9 H).
        destruct PreH9 as [j0 [[[Hj0lo Hj0hi] Hj0eq] Hbound]].
        exists j0. split.
        -- split.
           ++ split; lia.
           ++ rewrite app_Znth1 by (rewrite PreH6; lia). exact Hj0eq.
        -- intros j_2 Hj2.
           rewrite app_Znth1 by (rewrite PreH6; lia).
           apply Hbound. lia.
      * assert (k = i) by lia. subst k.
        exists i. split.
        -- split.
           ++ split; lia.
           ++ rewrite app_Znth2 by (rewrite PreH6; lia).
              rewrite PreH6.
              replace (i - i) with 0 by lia.
              simpl. reflexivity.
        -- intros j_2 Hj2.
              destruct (Z_lt_ge_dec j_2 i) as [Hjlt|Hjge].
              ** destruct (Z.eq_dec i 0) as [Hi0|Hi0].
                 --- subst i. lia.
                 --- assert (Hv : v = Znth (i - 1) l_prefix_2 0) by (apply PreH8; lia).
                     specialize (PreH9 (i - 1)).
                     assert (0 <= i - 1 /\ i - 1 < i) by lia.
                     specialize (PreH9 H).
                     destruct PreH9 as [j0 [[[Hj0lo' Hj0hi'] Hj0eq'] Hbound]].
                     specialize (Hbound j_2).
                     assert (0 <= j_2 /\ j_2 <= i - 1) by lia.
                     specialize (Hbound H0).
                     rewrite <- Hv in Hbound.
                     lia.
              ** assert (j_2 = i) by lia. subst j_2. lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  Exists (l_prefix_2 ++ v :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.seg out_pre 0 (i + 1) (l_prefix_2 ++ v :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures.
    + dump_pre_spatial; exact PreH3.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH6.
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite app_Znth2 by (rewrite PreH6; lia).
      rewrite PreH6.
      replace (((i + 1 - 1) - i)) with 0 by lia.
      simpl. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt|Hge].
      * specialize (PreH9 k). assert (0 <= k /\ k < i) by lia.
        specialize (PreH9 H).
        destruct PreH9 as [j0 [[[Hj0lo Hj0hi] Hj0eq] Hbound]].
        exists j0. split.
        -- split.
           ++ split; lia.
           ++ rewrite app_Znth1 by (rewrite PreH6; lia). exact Hj0eq.
        -- intros j_2 Hj2.
           rewrite app_Znth1 by (rewrite PreH6; lia).
           apply Hbound. lia.
      * assert (k = i) by lia. subst k.
        destruct (Z.eq_dec i 0) as [Hi0|Hi0].
        -- subst i.
           exists 0. split.
           ++ split; lia.
           ++ split.
              ** simpl.
                 assert (v = INT_MIN) by (apply PreH7; lia).
                 assert (Znth 0 l 0 <= INT_MIN) by exact PreH1.
                 lia.
              ** intros j_2 Hj2. assert (j_2 = 0) by lia. subst j_2.
                 assert (v = INT_MIN) by (apply PreH7; lia). lia.
        -- assert (Hv : v = Znth (i - 1) l_prefix_2 0) by (apply PreH8; lia).
           specialize (PreH9 (i - 1)).
           assert (0 <= i - 1 /\ i - 1 < i) by lia.
           specialize (PreH9 H).
           destruct PreH9 as [j0 [[[Hj0lo Hj0hi] Hj0eq] Hbound]].
           exists j0. split.
           ++ split.
              ** split; lia.
              ** rewrite app_Znth2 by (rewrite PreH6; lia).
                 rewrite PreH6.
                 replace (i - i) with 0 by lia.
                 simpl. rewrite Hv. exact Hj0eq.
           ++ intros j_2 Hj2.
                 destruct (Z_lt_ge_dec j_2 i) as [Hjlt|Hjge].
                 --- specialize (Hbound j_2). assert (0 <= j_2 /\ j_2 <= i - 1) by lia.
                     specialize (Hbound H0). rewrite <- Hv in Hbound. exact Hbound.
                 --- assert (j_2 = i) by lia. subst j_2. exact PreH1.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  Exists l_prefix.
  assert (Hi : i_2 = numbers_size_pre) by lia.
  subst i_2.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 out_size_pre l_prefix).
  replace (out_pre + 0 * sizeof(INT)) with out_pre by lia.
  replace (out_size_pre - 0) with out_size_pre by lia.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.full out_pre out_size_pre l_prefix).
  - split_pures.
    + dump_pre_spatial. rewrite PreH5. exact PreH2.
    + dump_pre_spatial. intros i Hi'.
      apply PreH8. lia.
    + dump_pre_spatial. reflexivity.
Qed.
