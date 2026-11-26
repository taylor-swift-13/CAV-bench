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
From SimpleC.EE.CAV.verify_20260611_172031579_p009_rolling_max Require Import p009_rolling_max_goal.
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
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  subst.
  split_pure_spatial.
  - sep_apply (IntArray.undef_full_split_to_undef_seg out0 0 (Zlength lv)).
    + repeat cancel.
      rewrite (IntArray.undef_seg_empty out0 0).
      rewrite (IntArray.seg_empty out0 0).
      entailer!.
    + lia.
  - split_pures;
      try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    unfold sublist.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - repeat cancel.
  - split_pures;
      try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    assert (Hrm_snoc :
      forall seed l x,
        running_max_val seed (l ++ x :: nil) =
        Z.max (running_max_val seed l) x).
    {
      intros seed l.
      revert seed.
      induction l as [| a l IH]; intros seed x; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    rewrite Hrm_snoc.
    replace (running_max_val INT_MIN (sublist 0 i lv)) with max by exact H7.
    symmetry.
    apply Z.max_r.
    lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - repeat cancel.
  - split_pures;
      try solve [dump_pre_spatial; try assumption; try lia].
    dump_pre_spatial.
    assert (Hrm_snoc :
      forall seed l x,
        running_max_val seed (l ++ x :: nil) =
        Z.max (running_max_val seed l) x).
    {
      intros seed l.
      revert seed.
      induction l as [| a l IH]; intros seed x; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    rewrite Hrm_snoc.
    replace (running_max_val INT_MIN (sublist 0 i lv)) with max by exact H7.
    symmetry.
    apply Z.max_l.
    lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_3 : p009_rolling_max_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - assert (Hrm_snoc :
      forall seed l x,
        running_max_val seed (l ++ x :: nil) =
        Z.max (running_max_val seed l) x).
    {
      intros seed l.
      revert seed.
      induction l as [| a l IH]; intros seed x; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    assert (Hroll_snoc :
      forall seed l x,
        rolling_max_f seed (l ++ x :: nil) =
        app (rolling_max_f seed l)
            (cons (running_max_val seed (l ++ x :: nil)) nil)).
    {
      intros seed l.
      revert seed.
      induction l as [| a l IH]; intros seed x; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.undef_seg out0 (i + 1) out_size0).
    assert (Hmax_snoc :
      max =
      running_max_val INT_MIN (sublist 0 i lv ++ Znth i lv 0 :: nil)).
    {
      rewrite H5.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      reflexivity.
    }
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    rewrite Hroll_snoc.
    rewrite <- Hmax_snoc.
    cancel (IntArray.seg out0 0 (i + 1)
      (app (rolling_max_f INT_MIN (sublist 0 i lv)) (cons max nil))).
  - split_pures;
      try solve [dump_pre_spatial; try assumption; try lia].
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  Exists (rolling_max_f INT_MIN lv).
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    assert (Hsub : sublist 0 numbers_size0 lv = lv).
    {
      replace numbers_size0 with (Zlength lv) by exact (eq_sym H3).
      apply sublist_self.
      reflexivity.
    }
    rewrite Hsub.
    rewrite H2.
    rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full out0 0 numbers_size0 (rolling_max_f INT_MIN lv)).
    replace (out0 + 0 * sizeof ( INT )) with out0 by lia.
    rewrite Z.sub_0_r.
    cancel (IntArray.full out0 numbers_size0 (rolling_max_f INT_MIN lv)).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_9_spec, prefix_max_at.
      split.
      * assert (Hroll_len :
            forall seed l, Zlength (rolling_max_f seed l) = Zlength l).
        {
          intros seed l.
          revert seed.
          induction l as [| a l IH]; intros seed; simpl.
          - reflexivity.
          - rewrite !Zlength_cons.
            rewrite IH.
            reflexivity.
        }
        apply Hroll_len.
      * intros i Hi.
        assert (HrangeZ :
            forall j, 0 <= j < Zlength lv -> INT_MIN <= Znth j lv 0 <= INT_MAX).
        {
          intros j Hj.
          unfold list_int_range in H8.
          unfold Znth.
          specialize (H8 (Z.to_nat j)).
          assert (Hnat : (Z.to_nat j < length lv)%nat).
          {
            apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
          }
          specialize (H8 Hnat).
          exact H8.
        }
        assert (Hrm_snoc :
          forall seed l x,
            running_max_val seed (l ++ x :: nil) =
            Z.max (running_max_val seed l) x).
        {
          intros seed l.
          revert seed.
          induction l as [| a l IH]; intros seed x; simpl.
          - reflexivity.
          - rewrite IH. reflexivity.
        }
        assert (Hroll_nth :
          forall seed l k,
            0 <= k < Zlength l ->
            Znth k (rolling_max_f seed l) 0 =
            running_max_val seed (sublist 0 (k + 1) l)).
        {
          intros seed l.
          revert seed.
          induction l as [| a l IH]; intros seed k Hk.
          - rewrite Zlength_nil in Hk. lia.
          - destruct (Z.eq_dec k 0) as [-> | Hnz].
            + simpl.
              rewrite Znth0_cons.
              unfold sublist.
              simpl.
              reflexivity.
            + assert (Hk' : 0 <= k - 1 < Zlength l).
              {
                rewrite Zlength_cons in Hk.
                lia.
              }
              simpl.
              rewrite Znth_cons by lia.
              rewrite IH by exact Hk'.
              assert (Htail :
                sublist 1 (k + 1) (a :: l) = sublist 0 k l).
              {
                rewrite (sublist_cons2 1 (k + 1) a l).
                2: { lia. }
                2: { rewrite Zlength_cons. lia. }
                replace (1 - 1) with 0 by lia.
                replace (k + 1 - 1) with k by lia.
                reflexivity.
              }
              rewrite (sublist_split 0 (k + 1) 1 (a :: l)).
              2: { lia. }
              2: { rewrite Zlength_cons. lia. }
              assert (Hsingle : sublist 0 1 (a :: l) = a :: nil).
              {
                unfold sublist.
                simpl.
                reflexivity.
              }
              rewrite Hsingle.
              rewrite Htail.
              simpl.
              replace (k - 1 + 1) with k by lia.
              reflexivity.
        }
        assert (Hprefix_running :
          forall pref,
            pref <> nil ->
            (forall j, 0 <= j < Zlength pref -> INT_MIN <= Znth j pref 0 <= INT_MAX) ->
            prefix_max_at pref (Zlength pref - 1) (running_max_val INT_MIN pref)).
        {
          intros pref.
          pattern pref.
          apply rev_ind.
          - intros Hnil. contradiction.
          - intros x l IH Hnnil Hrange_pref.
            destruct l as [| a l'].
            + simpl.
              split.
              * intros j Hj.
                assert (j = 0) by lia.
                subst j.
                simpl.
                apply Z.le_max_r.
              * exists 0.
                split; [lia|].
                simpl.
                assert (Hrange0 : INT_MIN <= Znth 0 (x :: nil) 0 <= INT_MAX).
                {
                  assert (Hk0 : 0 <= 0 < Zlength (x :: nil)).
                  {
                    change (Zlength (x :: nil)) with 1.
                    lia.
                  }
                  specialize (Hrange_pref 0 Hk0).
                  exact Hrange_pref.
                }
                destruct Hrange0 as [Hlo _].
                change (Znth 0 (x :: nil) 0) with x in Hlo.
                rewrite Z.max_r by exact Hlo.
                reflexivity.
            + assert (Hl_nonempty : (a :: l') <> nil) by discriminate.
              assert (Hrange_l :
                forall j, 0 <= j < Zlength (a :: l') ->
                  INT_MIN <= Znth j (a :: l') 0 <= INT_MAX).
              {
                intros j Hj.
                assert (Hj_pref : 0 <= j < Zlength ((a :: l') ++ x :: nil)).
                {
                  rewrite Zlength_app.
                  change (Zlength (x :: nil)) with 1.
                  lia.
                }
                specialize (Hrange_pref j Hj_pref).
                rewrite app_Znth1 in Hrange_pref.
                2: { exact Hj. }
                exact Hrange_pref.
              }
              specialize (IH Hl_nonempty Hrange_l).
              destruct IH as [IHbound IHexists].
              rewrite Hrm_snoc.
              split.
              * intros j Hj.
                destruct (Z_lt_ge_dec j (Zlength (a :: l'))) as [Hlt | Hge].
                -- specialize (IHbound j).
                   assert (0 <= j <= Zlength (a :: l') - 1).
                   {
                     rewrite Zlength_app in Hj.
                     change (Zlength (x :: nil)) with 1 in Hj.
                     lia.
                   }
                   specialize (IHbound H9).
                   rewrite app_Znth1.
                   2: { split; lia. }
                   eapply Z.le_trans; [apply IHbound|].
                   apply Z.le_max_l.
                -- assert (j = Zlength (a :: l')).
                   {
                     rewrite Zlength_app in Hj.
                     change (Zlength (x :: nil)) with 1 in Hj.
                     lia.
                   }
                   subst j.
                   rewrite app_Znth2.
                   2: { lia. }
                   rewrite Z.sub_diag.
                   simpl.
                   apply Z.le_max_r.
              * destruct (Z_le_gt_dec (running_max_val INT_MIN (a :: l')) x) as [Hle | Hgt].
                -- exists (Zlength (a :: l')).
                   split.
                   ++ pose proof (Zlength_nonneg (a :: l')) as Hlen_nonneg.
                      split.
                      ** exact Hlen_nonneg.
                      ** rewrite Zlength_app.
                         change (Zlength (x :: nil)) with 1.
                         lia.
                   ++ rewrite app_Znth2.
                      2: { pose proof (Zlength_nonneg (a :: l')) as Hlen_nonneg; lia. }
                      rewrite Z.sub_diag.
                      simpl.
                      rewrite Z.max_r by exact Hle.
                      reflexivity.
                -- destruct IHexists as [j [Hj Hjv]].
                   exists j.
                   split.
                   ++ rewrite Zlength_app.
                      change (Zlength (x :: nil)) with 1.
                      lia.
                   ++ rewrite app_Znth1.
                      2: { split; lia. }
                      rewrite Hjv.
                      rewrite Z.max_l by lia.
                      reflexivity.
        }
        assert (Hroll_len' :
          forall seed l, Zlength (rolling_max_f seed l) = Zlength l).
        {
          intros seed l.
          revert seed.
          induction l as [| a l IH]; intros seed; simpl.
          - reflexivity.
          - rewrite !Zlength_cons.
            rewrite IH.
            reflexivity.
        }
        assert (Hpref_eq :
          Znth i (rolling_max_f INT_MIN lv) 0 =
          running_max_val INT_MIN (sublist 0 (i + 1) lv)).
        {
          rewrite Hroll_len' in Hi.
          apply Hroll_nth.
          exact Hi.
        }
        rewrite Hpref_eq.
        assert (Hrange_pref :
          forall j, 0 <= j < Zlength (sublist 0 (i + 1) lv) ->
            INT_MIN <= Znth j (sublist 0 (i + 1) lv) 0 <= INT_MAX).
        {
          intros j Hj.
          assert (Hi_lv : 0 <= i < Zlength lv).
          {
            rewrite <- (Hroll_len' INT_MIN lv).
            exact Hi.
          }
          assert (Hi1 : 0 <= i + 1 <= Zlength lv) by lia.
          rewrite Zlength_sublist0 in Hj by exact Hi1.
          rewrite Znth_sublist0 by exact Hj.
          apply HrangeZ.
          lia.
        }
        pose proof (Hprefix_running (sublist 0 (i + 1) lv)) as Hpref.
        assert (Hpref_nonempty : sublist 0 (i + 1) lv <> nil).
        {
          assert (Hi_lv : 0 <= i < Zlength lv).
          {
            rewrite <- (Hroll_len' INT_MIN lv).
            exact Hi.
          }
          assert (Hi1 : 0 <= i + 1 <= Zlength lv) by lia.
          intro Hnil.
          assert (Hlen_pref : Zlength (sublist 0 (i + 1) lv) = i + 1).
          {
            apply Zlength_sublist0.
            exact Hi1.
          }
          rewrite Hnil in Hlen_pref.
          rewrite Zlength_nil in Hlen_pref.
          lia.
        }
        specialize (Hpref Hpref_nonempty Hrange_pref).
        destruct Hpref as [Hbound Hexists].
        assert (Hprefix_lv :
          prefix_max_at lv i
            (running_max_val INT_MIN (sublist 0 (i + 1) lv))).
        {
          assert (Hi_lv : 0 <= i < Zlength lv).
          {
            rewrite <- (Hroll_len' INT_MIN lv).
            exact Hi.
          }
          assert (Hi1 : 0 <= i + 1 <= Zlength lv) by lia.
          split.
          - intros j Hj.
            assert (Hj_lt : 0 <= j < i + 1) by lia.
            assert (Hj_pref : 0 <= j <= Zlength (sublist 0 (i + 1) lv) - 1).
            {
              rewrite Zlength_sublist0 by exact Hi1.
              lia.
            }
            specialize (Hbound j Hj_pref).
            rewrite (Znth_sublist0 0 j (i + 1) lv) in Hbound by exact Hj_lt.
            exact Hbound.
          - destruct Hexists as [j [Hj Hjv]].
            exists j.
            assert (Hj_lt : 0 <= j < i + 1).
            {
              rewrite Zlength_sublist0 in Hj by exact Hi1.
              lia.
            }
            split; [rewrite Zlength_sublist0 in Hj by exact Hi1; lia|].
            rewrite (Znth_sublist0 0 j (i + 1) lv) in Hjv by exact Hj_lt.
            exact Hjv.
        }
        exact Hprefix_lv.
Qed.
