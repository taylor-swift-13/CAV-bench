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
From SimpleC.EE.CAV.verify_20260702_03405330721_p009_rolling_max Require Import p009_rolling_max_goal.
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
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre out_size_pre).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.undef_seg out_pre 0 out_size_pre).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; compute; reflexivity.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      change (sublist 0 0 lv) with (@nil Z).
      unfold problem_9_spec.
      split.
      * simpl. lia.
      * intros k Hk.
        exfalso.
        change (Zlength (@nil Z)) with 0 in Hk.
        lia.
    + dump_pre_spatial. intros _. reflexivity.
    + dump_pre_spatial. intros Hlt. lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlen.
  Exists (out_prefix_2 ++ max :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (out_prefix_2 ++ max :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H6.
      lia.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial.
      pose proof H9 as Hspec_prev.
      unfold problem_9_spec in Hspec_prev |- *.
      destruct Hspec_prev as [Hlen_prev Hspec_prev].
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil.
        rewrite H6.
        rewrite Zlength_sublist0 by (rewrite Hlen; lia).
        lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hk_lt | Hk_ge].
        { assert (Hk_old : 0 <= k < Zlength out_prefix_2) by (rewrite H6; lia).
          specialize (Hspec_prev k Hk_old).
          destruct Hspec_prev as [Hupper Hex].
          split.
          - intros j Hj.
            specialize (Hupper j Hj).
            rewrite app_Znth1 by (rewrite H6; lia).
            rewrite Znth_sublist0 by lia.
            rewrite Znth_sublist0 in Hupper by lia.
            exact Hupper.
          - destruct Hex as [j [Hjrange Hjval]].
            exists j.
            split; [exact Hjrange |].
            rewrite app_Znth1 by (rewrite H6; lia).
            rewrite Znth_sublist0 by lia.
            rewrite Znth_sublist0 in Hjval by lia.
            exact Hjval.
        }
        { assert (Hki : k = i).
          { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
            rewrite H6 in Hk.
            lia.
          }
          subst k.
          split.
          - intros j Hj.
            destruct (Z_lt_ge_dec j i) as [Hj_lt | Hj_ge].
            + destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
              * subst i. lia.
              * assert (Hi_pos : 0 < i) by lia.
                assert (Hold_idx : 0 <= i - 1 < Zlength out_prefix_2) by (rewrite H6; lia).
                specialize (Hspec_prev (i - 1) Hold_idx).
                destruct Hspec_prev as [Hprev_upper _].
                specialize (Hprev_upper j).
                assert (Hjr : 0 <= j <= i - 1) by lia.
                specialize (Hprev_upper Hjr).
                rewrite Znth_sublist0 in Hprev_upper by lia.
                rewrite <- H11 in Hprev_upper by exact Hi_pos.
                rewrite Znth_sublist0 by lia.
                rewrite app_Znth2 by (rewrite H6; lia).
                rewrite H6.
                replace (i - i) with 0 by lia.
                simpl.
                exact Hprev_upper.
            + assert (Hj_eq : j = i) by lia.
              subst j.
              rewrite Znth_sublist0 by lia.
              rewrite app_Znth2 by (rewrite H6; lia).
              rewrite H6.
              replace (i - i) with 0 by lia.
              simpl.
              exact H.
          - destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
            + subst i.
              exists 0.
              split; [lia |].
              assert (Hcur_range : INT_MIN <= Znth 0 lv 0 <= INT_MAX).
              { unfold list_int_range in H8.
                change (Znth 0 lv 0) with (nth (Z.to_nat 0) lv 0).
                specialize (H8 0%nat).
                simpl in H8.
                assert (Hnat : (0 < length lv)%nat).
                { apply Nat2Z.inj_lt.
                  simpl.
                  rewrite <- Zlength_correct.
                  rewrite Hlen.
                  lia.
                }
                specialize (H8 Hnat).
                exact H8.
              }
              rewrite Znth_sublist0 by lia.
              assert (Hmax0 : max = INT_MIN).
              { apply H10. lia. }
              rewrite Hmax0.
              rewrite Hi0.
              rewrite app_Znth2 by (rewrite Hi0; lia).
              rewrite Hi0.
              replace (0 - 0) with 0 by lia.
              change (Znth 0 (INT_MIN :: nil) 0) with INT_MIN.
              rewrite Hi0 in H.
              rewrite Hmax0 in H.
              lia.
            + assert (Hi_pos : 0 < i) by lia.
              assert (Hold_idx : 0 <= i - 1 < Zlength out_prefix_2) by (rewrite H6; lia).
              specialize (Hspec_prev (i - 1) Hold_idx).
              destruct Hspec_prev as [_ [j [Hjrange Hjval]]].
              exists j.
              split; [lia |].
              rewrite Znth_sublist0 by lia.
              rewrite Znth_sublist0 in Hjval by lia.
              rewrite <- H11 in Hjval by exact Hi_pos.
              rewrite app_Znth2 by (rewrite H6; lia).
              rewrite H6.
              replace (i - i) with 0 by lia.
              change (Znth 0 (max :: nil) 0) with max.
              exact Hjval.
        }
    + dump_pre_spatial. intros Hzero. lia.
    + dump_pre_spatial.
      intros _.
      replace (i + 1 - 1) with i by lia.
      rewrite app_Znth2 by (rewrite H6; lia).
      rewrite H6.
      replace (i - i) with 0 by lia.
      simpl.
      reflexivity.
    + dump_pre_spatial; exact H12.
    + dump_pre_spatial; exact H13.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlen.
  assert (Hcur_range : INT_MIN <= Znth i lv 0 <= INT_MAX).
  { unfold list_int_range in H8.
    change (Znth i lv 0) with (nth (Z.to_nat i) lv 0).
    apply H8.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    rewrite Hlen.
    lia.
  }
  Exists (out_prefix_2 ++ Znth i lv 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (out_prefix_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H6.
      lia.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial.
      pose proof H9 as Hspec_prev.
      unfold problem_9_spec in Hspec_prev |- *.
      destruct Hspec_prev as [Hlen_prev Hspec_prev].
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil.
        rewrite H6.
        rewrite Zlength_sublist0 by (rewrite Hlen; lia).
        lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hk_lt | Hk_ge].
        { assert (Hk_old : 0 <= k < Zlength out_prefix_2) by (rewrite H6; lia).
          specialize (Hspec_prev k Hk_old).
          destruct Hspec_prev as [Hupper Hex].
          split.
          - intros j Hj.
            specialize (Hupper j Hj).
            rewrite app_Znth1 by (rewrite H6; lia).
            rewrite Znth_sublist0 by lia.
            rewrite Znth_sublist0 in Hupper by lia.
            exact Hupper.
          - destruct Hex as [j [Hjrange Hjval]].
            exists j.
            split; [exact Hjrange |].
            rewrite app_Znth1 by (rewrite H6; lia).
            rewrite Znth_sublist0 by lia.
            rewrite Znth_sublist0 in Hjval by lia.
            exact Hjval.
        }
        { assert (Hki : k = i).
          { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
            rewrite H6 in Hk.
            lia.
          }
          subst k.
          split.
          - intros j Hj.
            destruct (Z_lt_ge_dec j i) as [Hj_lt | Hj_ge].
            + destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
              * subst i. lia.
              * assert (Hi_pos : 0 < i) by lia.
                assert (Hold_idx : 0 <= i - 1 < Zlength out_prefix_2) by (rewrite H6; lia).
                specialize (Hspec_prev (i - 1) Hold_idx).
                destruct Hspec_prev as [Hprev_upper _].
                specialize (Hprev_upper j).
                assert (Hjr : 0 <= j <= i - 1) by lia.
                specialize (Hprev_upper Hjr).
                rewrite Znth_sublist0 in Hprev_upper by lia.
                rewrite <- H11 in Hprev_upper by exact Hi_pos.
                rewrite Znth_sublist0 by lia.
                rewrite app_Znth2 by (rewrite H6; lia).
                rewrite H6.
                replace (i - i) with 0 by lia.
                change (Znth 0 (Znth i lv 0 :: nil) 0) with (Znth i lv 0).
                lia.
            + assert (Hj_eq : j = i) by lia.
              subst j.
              rewrite Znth_sublist0 by lia.
              rewrite app_Znth2 by (rewrite H6; lia).
              rewrite H6.
              replace (i - i) with 0 by lia.
              change (Znth 0 (Znth i lv 0 :: nil) 0) with (Znth i lv 0).
              lia.
          - exists i.
            split; [lia |].
            rewrite Znth_sublist0 by lia.
            rewrite app_Znth2 by (rewrite H6; lia).
            rewrite H6.
            replace (i - i) with 0 by lia.
            change (Znth 0 (Znth i lv 0 :: nil) 0) with (Znth i lv 0).
            reflexivity.
        }
    + dump_pre_spatial. intros Hzero. lia.
    + dump_pre_spatial.
      intros _.
      replace (i + 1 - 1) with i by lia.
      rewrite app_Znth2 by (rewrite H6; lia).
      rewrite H6.
      replace (i - i) with 0 by lia.
      simpl.
      reflexivity.
    + dump_pre_spatial. exact (proj1 Hcur_range).
    + dump_pre_spatial. exact (proj2 Hcur_range).
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlen.
  Exists out_prefix.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  rewrite Hi in H8.
  rewrite (sublist_self lv numbers_size_pre) in H8 by exact (eq_sym Hlen).
  rewrite Hi.
  rewrite H2.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 numbers_size_pre out_prefix).
  replace (out_pre + 0 * sizeof ( INT )) with out_pre by lia.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - cancel (IntArray.full out_pre numbers_size_pre out_prefix).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - split_pures.
    dump_pre_spatial.
    exact H8.
Qed.
