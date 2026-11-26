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
From SimpleC.EE.CAV.verify_20260621_0341017028_p114_minSubArraySum Require Import p114_minSubArraySum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM Require Import long_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import long_array_strategy_proof.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p114_minSubArraySum.
Local Open Scope sac.

Lemma proof_of_p114_minSubArraySum_safety_wit_5 : p114_minSubArraySum_safety_wit_5.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - destruct H5 as [_ [Hrange _]].
    pose proof (Hrange i ltac:(lia)) as Hr.
    rewrite <- H8 in Hr.
    unfold LLONG_MIN, LLONG_MAX in Hr.
    lia.
  - destruct H5 as [_ [Hrange _]].
    pose proof (Hrange i ltac:(lia)) as Hr.
    rewrite <- H8 in Hr.
    unfold LLONG_MIN, LLONG_MAX in Hr.
    lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_1 : p114_minSubArraySum_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_2_1 : p114_minSubArraySum_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (LongArray.full nums_pre nums_size_pre nums_l).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold min_suffix_prefix in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.to_nat i) eqn:Hi; try lia.
      assert (HiZ : i = Z.of_nat (S n)) by lia.
      rewrite HiZ in *.
      simpl in H9, H10.
      simpl.
      rewrite <- H9.
      destruct (current <? 0) eqn:Hcur.
      * reflexivity.
      * apply Z.ltb_ge in Hcur; lia.
    + unfold min_subarray_prefix, min_suffix_prefix in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.to_nat i) eqn:Hi; try lia.
      assert (HiZ : i = Z.of_nat (S n)) by lia.
      rewrite HiZ in *.
      simpl in H9, H10.
      simpl.
      rewrite <- H10.
      rewrite <- H9.
      destruct (current <? 0) eqn:Hcur.
      * destruct (current + Znth (Z.pos (Pos.of_succ_nat n)) nums_l 0 <? min) eqn:Hmin.
        -- reflexivity.
        -- change (Z.pos (Pos.of_succ_nat n)) with (Z.of_nat (S n)) in Hmin.
           apply Z.ltb_ge in Hmin; lia.
      * apply Z.ltb_ge in Hcur; lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_2_2 : p114_minSubArraySum_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (LongArray.full nums_pre nums_size_pre nums_l).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold min_suffix_prefix in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.to_nat i) eqn:Hi; try lia.
      assert (HiZ : i = Z.of_nat (S n)) by lia.
      rewrite HiZ in *.
      simpl in H9, H10.
      simpl.
      rewrite <- H9.
      destruct (current <? 0) eqn:Hcur.
      * apply Z.ltb_lt in Hcur; lia.
      * reflexivity.
    + unfold min_subarray_prefix, min_suffix_prefix in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.to_nat i) eqn:Hi; try lia.
      assert (HiZ : i = Z.of_nat (S n)) by lia.
      rewrite HiZ in *.
      simpl in H9, H10.
      simpl.
      rewrite <- H10.
      rewrite <- H9.
      destruct (current <? 0) eqn:Hcur.
      * apply Z.ltb_lt in Hcur; lia.
      * destruct (Znth (Z.pos (Pos.of_succ_nat n)) nums_l 0 <? min) eqn:Hmin.
        -- reflexivity.
        -- change (Z.pos (Pos.of_succ_nat n)) with (Z.of_nat (S n)) in Hmin.
           apply Z.ltb_ge in Hmin; lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_2_3 : p114_minSubArraySum_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (LongArray.full nums_pre nums_size_pre nums_l).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold min_suffix_prefix in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.to_nat i) eqn:Hi; try lia.
      assert (HiZ : i = Z.of_nat (S n)) by lia.
      rewrite HiZ in *.
      simpl in H9, H10.
      simpl.
      rewrite <- H9.
      destruct (current <? 0) eqn:Hcur.
      * apply Z.ltb_lt in Hcur; lia.
      * reflexivity.
    + unfold min_subarray_prefix, min_suffix_prefix in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.to_nat i) eqn:Hi; try lia.
      assert (HiZ : i = Z.of_nat (S n)) by lia.
      rewrite HiZ in *.
      simpl in H9, H10.
      simpl.
      rewrite <- H10.
      rewrite <- H9.
      destruct (current <? 0) eqn:Hcur.
      * apply Z.ltb_lt in Hcur; lia.
      * destruct (Znth (Z.pos (Pos.of_succ_nat n)) nums_l 0 <? min) eqn:Hmin.
        -- change (Z.pos (Pos.of_succ_nat n)) with (Z.of_nat (S n)) in Hmin.
           apply Z.ltb_lt in Hmin; lia.
        -- reflexivity.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_2_4 : p114_minSubArraySum_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (LongArray.full nums_pre nums_size_pre nums_l).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold min_suffix_prefix in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.to_nat i) eqn:Hi; try lia.
      assert (HiZ : i = Z.of_nat (S n)) by lia.
      rewrite HiZ in *.
      simpl in H9, H10.
      simpl.
      rewrite <- H9.
      destruct (current <? 0) eqn:Hcur.
      * reflexivity.
      * apply Z.ltb_ge in Hcur; lia.
    + unfold min_subarray_prefix, min_suffix_prefix in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.to_nat i) eqn:Hi; try lia.
      assert (HiZ : i = Z.of_nat (S n)) by lia.
      rewrite HiZ in *.
      simpl in H9, H10.
      simpl.
      rewrite <- H10.
      rewrite <- H9.
      destruct (current <? 0) eqn:Hcur.
      * destruct (current + Znth (Z.pos (Pos.of_succ_nat n)) nums_l 0 <? min) eqn:Hmin.
        -- change (Z.pos (Pos.of_succ_nat n)) with (Z.of_nat (S n)) in Hmin.
           apply Z.ltb_lt in Hmin; lia.
        -- reflexivity.
      * apply Z.ltb_ge in Hcur; lia.
Qed.

Lemma proof_of_p114_minSubArraySum_return_wit_1 : p114_minSubArraySum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (LongArray.full nums_pre nums_size_pre nums_l).
  - split_pures; dump_pre_spatial.
    subst min.
    assert (Hi_eq : i = Zlength nums_l) by lia.
    rewrite Hi_eq.
    unfold min_subarray_prefix.
    rewrite <- H2.
    replace (Z.to_nat nums_size_pre) with (Z.to_nat (Zlength nums_l)) by lia.
    assert (Hlist_sum_app : forall l1 l2 : list Z,
      list_sum (l1 ++ l2) = list_sum l1 + list_sum l2).
    {
      intros l1 l2.
      unfold list_sum.
      rewrite fold_left_app.
      assert (Hacc : forall l acc, fold_left Z.add l acc = acc + fold_left Z.add l 0).
      {
        induction l as [| a l IH]; intros acc; simpl; [lia |].
        rewrite IH.
        rewrite (IH a).
        lia.
      }
      rewrite Hacc.
      lia.
    }
    assert (Hlist_sum_single : forall x : Z, list_sum (x :: nil) = x).
    { intros x. unfold list_sum. simpl. lia. }
    assert (Hlist_sum_snoc : forall lo hi : Z,
      0 <= lo <= hi ->
      hi + 1 <= Zlength nums_l ->
      list_sum (sublist lo (hi + 1) nums_l) =
        list_sum (sublist lo hi nums_l) + Znth hi nums_l 0).
    {
      intros lo hi Hlo Hhi.
      rewrite (sublist_split lo (hi + 1) hi nums_l) by lia.
      rewrite Hlist_sum_app.
      rewrite (sublist_single 0 hi nums_l) by lia.
      rewrite Hlist_sum_single.
      lia.
    }
    assert (Hsuffix_single : 1 <= Zlength nums_l ->
      exists lo : Z,
        (0 <= lo /\ lo < 1) /\
        (forall lo' : Z,
          0 <= lo' /\ lo' < 1 ->
          Znth 0 nums_l 0 <= list_sum (sublist lo' 1 nums_l)) /\
        Znth 0 nums_l 0 = list_sum (sublist lo 1 nums_l)).
    {
      intros Hlen.
      assert (Hzero : Znth 0 nums_l 0 = list_sum (sublist 0 1 nums_l)).
      {
        replace (sublist 0 1 nums_l) with (sublist 0 (0 + 1) nums_l) by (f_equal; lia).
        rewrite (sublist_single 0 0 nums_l) by lia.
        rewrite Hlist_sum_single.
        reflexivity.
      }
      exists 0. split; [lia |].
      split; [| exact Hzero].
      intros lo Hlo.
      assert (lo = 0) by lia.
      subst lo.
      lia.
    }
    assert (Hsubarray_single : 1 <= Zlength nums_l ->
      exists p : Z * Z,
        (let '(lo, hi) := p in 0 <= lo /\ lo < hi /\ hi <= 1) /\
        (forall p' : Z * Z,
          (let '(lo, hi) := p' in 0 <= lo /\ lo < hi /\ hi <= 1) ->
          Znth 0 nums_l 0 <=
            (let '(lo, hi) := p' in list_sum (sublist lo hi nums_l))) /\
        Znth 0 nums_l 0 =
          (let '(lo, hi) := p in list_sum (sublist lo hi nums_l))).
    {
      intros Hlen.
      assert (Hzero : Znth 0 nums_l 0 = list_sum (sublist 0 1 nums_l)).
      {
        replace (sublist 0 1 nums_l) with (sublist 0 (0 + 1) nums_l) by (f_equal; lia).
        rewrite (sublist_single 0 0 nums_l) by lia.
        rewrite Hlist_sum_single.
        reflexivity.
      }
      exists (0, 1). simpl.
      split; [lia |].
      split; [| exact Hzero].
      intros [lo hi] Hp; simpl in *.
      assert (lo = 0 /\ hi = 1) as [-> ->] by lia.
      lia.
    }
    assert (Hsuffix_step : forall (k cur : Z),
      1 <= k ->
      k + 1 <= Zlength nums_l ->
      (exists lo : Z,
        (0 <= lo /\ lo < k) /\
        (forall lo' : Z,
          0 <= lo' /\ lo' < k ->
          cur <= list_sum (sublist lo' k nums_l)) /\
        cur = list_sum (sublist lo k nums_l)) ->
      exists lo : Z,
        (0 <= lo /\ lo < k + 1) /\
        (forall lo' : Z,
          0 <= lo' /\ lo' < k + 1 ->
          (if cur <? 0 then cur + Znth k nums_l 0 else Znth k nums_l 0) <=
            list_sum (sublist lo' (k + 1) nums_l)) /\
        (if cur <? 0 then cur + Znth k nums_l 0 else Znth k nums_l 0) =
          list_sum (sublist lo (k + 1) nums_l)).
    {
      intros k cur Hk Hlen Hcur.
      destruct Hcur as [lo0 [Hlo0 [Hlo0_min Hlo0_eq]]].
      simpl in Hlo0, Hlo0_min.
      destruct (cur <? 0) eqn:Hcur_neg.
      - apply Z.ltb_lt in Hcur_neg.
        exists lo0. split.
        + lia.
        + split.
          * intros lo Hlo.
          rewrite Hlist_sum_snoc by lia.
          destruct (Z.eq_dec lo k) as [-> | Hneq].
            -- rewrite (Zsublist_nil nums_l k k) by lia.
               unfold list_sum; simpl.
               lia.
            -- assert (Hlo_old : 0 <= lo /\ lo < k) by lia.
               specialize (Hlo0_min lo Hlo_old).
               lia.
          * rewrite Hlist_sum_snoc by lia.
            rewrite Hlo0_eq.
            reflexivity.
      - apply Z.ltb_ge in Hcur_neg.
        exists k. split.
        + lia.
        + split.
          * intros lo Hlo.
          destruct (Z.eq_dec lo k) as [-> | Hneq].
            -- rewrite (sublist_single 0 k nums_l) by lia.
               rewrite Hlist_sum_single.
               lia.
            -- assert (Hlo_old : 0 <= lo /\ lo < k) by lia.
               rewrite Hlist_sum_snoc by lia.
               specialize (Hlo0_min lo Hlo_old).
               lia.
          * rewrite (sublist_single 0 k nums_l) by lia.
            rewrite Hlist_sum_single.
            reflexivity.
    }
    assert (Hsubarray_step : forall (k res cur : Z),
      1 <= k ->
      k + 1 <= Zlength nums_l ->
      (exists p : Z * Z,
        (let '(lo, hi) := p in 0 <= lo /\ lo < hi /\ hi <= k) /\
        (forall p' : Z * Z,
          (let '(lo, hi) := p' in 0 <= lo /\ lo < hi /\ hi <= k) ->
          res <= (let '(lo, hi) := p' in list_sum (sublist lo hi nums_l))) /\
        res = (let '(lo, hi) := p in list_sum (sublist lo hi nums_l))) ->
      (exists lo : Z,
        (0 <= lo /\ lo < k + 1) /\
        (forall lo' : Z,
          0 <= lo' /\ lo' < k + 1 ->
          cur <= list_sum (sublist lo' (k + 1) nums_l)) /\
        cur = list_sum (sublist lo (k + 1) nums_l)) ->
      exists p : Z * Z,
        (let '(lo, hi) := p in 0 <= lo /\ lo < hi /\ hi <= k + 1) /\
        (forall p' : Z * Z,
          (let '(lo, hi) := p' in 0 <= lo /\ lo < hi /\ hi <= k + 1) ->
          (if cur <? res then cur else res) <=
            (let '(lo, hi) := p' in list_sum (sublist lo hi nums_l))) /\
        (if cur <? res then cur else res) =
          (let '(lo, hi) := p in list_sum (sublist lo hi nums_l))).
    {
      intros k res cur Hk Hlen Hres Hcur.
      destruct Hres as [[lo0 hi0] [Hp0 [Hp0_min Hp0_eq]]].
      destruct Hcur as [s [Hs [Hs_min Hs_eq]]].
      simpl in Hp0, Hp0_min, Hs, Hs_min.
      destruct (cur <? res) eqn:Hcur_res.
      - apply Z.ltb_lt in Hcur_res.
        exists (s, k + 1). split.
        + simpl; lia.
        + split.
          * intros [lo hi] Hpair.
            simpl in Hpair.
          destruct (Z.eq_dec hi (k + 1)) as [-> | Hhi].
            -- specialize (Hs_min lo ltac:(lia)).
               exact Hs_min.
            -- assert (Hpair_old : 0 <= lo /\ lo < hi /\ hi <= k) by lia.
               specialize (Hp0_min (lo, hi) Hpair_old).
               rewrite Hp0_eq in Hp0_min.
               rewrite Hs_eq.
               lia.
          * rewrite Hs_eq.
            reflexivity.
      - apply Z.ltb_ge in Hcur_res.
        exists (lo0, hi0). split.
        + simpl; lia.
        + split.
          * intros [lo hi] Hpair.
            simpl in Hpair.
          destruct (Z.eq_dec hi (k + 1)) as [-> | Hhi].
            -- specialize (Hs_min lo ltac:(lia)).
               rewrite Hp0_eq.
               rewrite Hs_eq in Hs_min.
               lia.
            -- assert (Hpair_old : 0 <= lo /\ lo < hi /\ hi <= k) by lia.
               specialize (Hp0_min (lo, hi) Hpair_old).
               exact Hp0_min.
          * rewrite Hp0_eq.
            reflexivity.
    }
    assert (Hsuffix_prefix : forall n : nat,
      1 <= Z.of_nat n <= Zlength nums_l ->
      exists lo : Z,
        (0 <= lo /\ lo < Z.of_nat n) /\
        (forall lo' : Z,
          0 <= lo' /\ lo' < Z.of_nat n ->
          min_suffix_prefix_nat n nums_l <=
            list_sum (sublist lo' (Z.of_nat n) nums_l)) /\
        min_suffix_prefix_nat n nums_l =
          list_sum (sublist lo (Z.of_nat n) nums_l)).
    {
      induction n as [| n IH]; intros Hn; [lia |].
      destruct n as [| n].
      - simpl. apply Hsuffix_single. lia.
      - simpl.
        change (match n with
                | O => Znth 0 nums_l 0
                | S _ =>
                    if min_suffix_prefix_nat n nums_l <? 0
                    then min_suffix_prefix_nat n nums_l + Znth (Z.of_nat n) nums_l 0
                    else Znth (Z.of_nat n) nums_l 0
                end) with (min_suffix_prefix_nat (S n) nums_l).
        change (Z.pos (Pos.of_succ_nat n)) with (Z.of_nat (S n)).
        replace (Z.pos (Pos.succ (Pos.of_succ_nat n))) with (Z.of_nat (S n) + 1) by lia.
        replace (Z.of_nat (S (S n))) with (Z.of_nat (S n) + 1) by lia.
        eapply (Hsuffix_step (Z.of_nat (S n))
                (min_suffix_prefix_nat (S n) nums_l)); try lia.
        apply IH; lia.
    }
    assert (Hsubarray_prefix : forall n : nat,
      1 <= Z.of_nat n <= Zlength nums_l ->
      exists p : Z * Z,
        (let '(lo, hi) := p in 0 <= lo /\ lo < hi /\ hi <= Z.of_nat n) /\
        (forall p' : Z * Z,
          (let '(lo, hi) := p' in 0 <= lo /\ lo < hi /\ hi <= Z.of_nat n) ->
          min_subarray_prefix_nat n nums_l <=
            (let '(lo, hi) := p' in list_sum (sublist lo hi nums_l))) /\
        min_subarray_prefix_nat n nums_l =
          (let '(lo, hi) := p in list_sum (sublist lo hi nums_l))).
    {
      induction n as [| n IH]; intros Hn; [lia |].
      destruct n as [| n].
      - simpl. apply Hsubarray_single. lia.
      - simpl.
        change (match n with
                | O => Znth 0 nums_l 0
                | S _ =>
                    if min_suffix_prefix_nat n nums_l <? 0
                    then min_suffix_prefix_nat n nums_l + Znth (Z.of_nat n) nums_l 0
                    else Znth (Z.of_nat n) nums_l 0
                end) with (min_suffix_prefix_nat (S n) nums_l).
        change (Z.pos (Pos.of_succ_nat n)) with (Z.of_nat (S n)).
        replace (Z.pos (Pos.succ (Pos.of_succ_nat n))) with (Z.of_nat (S n) + 1) by lia.
        replace (Z.of_nat (S (S n))) with (Z.of_nat (S n) + 1) by lia.
        eapply (Hsubarray_step (Z.of_nat (S n))
                (min_subarray_prefix_nat (S n) nums_l)
                (min_suffix_prefix_nat (S (S n)) nums_l)); try lia.
        + apply IH; lia.
        + replace (Z.of_nat (S n) + 1) with (Z.of_nat (S (S n))) by lia.
          apply Hsuffix_prefix; lia.
    }
    pose proof (Hsubarray_prefix (Z.to_nat (Zlength nums_l))) as Hmin_value.
    rewrite Z2Nat.id in Hmin_value by lia.
    specialize (Hmin_value ltac:(lia)).
    unfold problem_114_spec.
    destruct Hmin_value as [[lo hi] [Hrange [Hminimal Hvalue]]].
    simpl in Hrange, Hminimal.
    split.
    + exists (sublist lo hi nums_l).
      split.
      * intro Hnil.
        pose proof (Zlength_sublist lo hi nums_l ltac:(split; lia)) as Hsub_len.
        rewrite Hnil in Hsub_len.
        rewrite Zlength_nil in Hsub_len.
        lia.
      * split.
        -- exists (sublist 0 lo nums_l), (sublist hi (Zlength nums_l) nums_l).
           assert (Hdecomp :
             nums_l =
             sublist 0 lo nums_l ++ sublist lo hi nums_l ++
             sublist hi (Zlength nums_l) nums_l).
           {
             rewrite <- (sublist_self nums_l (Zlength nums_l)) at 1 by reflexivity.
             rewrite (sublist_split 0 (Zlength nums_l) lo nums_l) at 1 by lia.
             rewrite (sublist_split lo (Zlength nums_l) hi nums_l) at 1 by lia.
             reflexivity.
           }
           exact Hdecomp.
        -- symmetry; exact Hvalue.
    + intros sub_array Hsub_nonempty [prefix [suffix Hnums]].
      assert (Hlohi : 0 <= Zlength prefix /\
                     Zlength prefix < Zlength prefix + Zlength sub_array /\
                     Zlength prefix + Zlength sub_array <= Zlength nums_l).
      {
        rewrite Hnums.
        repeat rewrite Zlength_app.
        pose proof (Zlength_nonneg prefix).
        pose proof (Zlength_nonneg sub_array).
        pose proof (Zlength_nonneg suffix).
        assert (Zlength sub_array <> 0).
        { intro Hz. apply Hsub_nonempty. apply Zlength_nil_inv. lia. }
        lia.
      }
      specialize (Hminimal (Zlength prefix, Zlength prefix + Zlength sub_array) Hlohi).
      simpl in Hminimal.
      rewrite Hnums.
      rewrite Hnums in Hminimal.
      rewrite (sublist_split_app_r (Zlength prefix)
                (Zlength prefix + Zlength sub_array)
                (Zlength prefix) prefix (sub_array ++ suffix)) in Hminimal by lia.
      replace (Zlength prefix + Zlength sub_array - Zlength prefix)
        with (Zlength sub_array) in Hminimal by lia.
      replace (Zlength prefix - Zlength prefix) with 0 in Hminimal by lia.
      rewrite (sublist_split_app_l 0 (Zlength sub_array) sub_array suffix) in Hminimal by lia.
      rewrite sublist_self in Hminimal by reflexivity.
      exact Hminimal.
Qed.
