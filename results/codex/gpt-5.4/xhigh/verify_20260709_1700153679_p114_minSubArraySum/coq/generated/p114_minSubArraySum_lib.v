Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import p114_minSubArraySum.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition prefix_subarray_sum_114 (l : list Z) (lo hi : Z) : Z :=
  zsum_114 (sublist lo hi l).

Definition prefix_suffix_sum_114 (l : list Z) (hi : Z) (lo : Z) : Z :=
  prefix_subarray_sum_114 l lo hi.

Definition MinSuffixSumPrefix (l : list Z) (i ans : Z) : Prop :=
  exists lo,
    0 <= lo /\ lo < i /\
    ans = prefix_suffix_sum_114 l i lo /\
    forall lo',
      0 <= lo' /\ lo' < i ->
      ans <= prefix_suffix_sum_114 l i lo'.

Definition MinSubarraySumPrefix (l : list Z) (i ans : Z) : Prop :=
  exists lo hi,
    0 <= lo /\ lo < hi /\ hi <= i /\
    ans = prefix_subarray_sum_114 l lo hi /\
    forall lo' hi',
      0 <= lo' /\ lo' < hi' /\ hi' <= i ->
      ans <= prefix_subarray_sum_114 l lo' hi'.

Lemma zsum_114_acc :
  forall (l : list Z) (acc : Z),
    fold_left Z.add l acc = acc + zsum_114 l.
Proof.
  induction l as [| x l IH]; intros acc; simpl.
  - unfold zsum_114. simpl. rewrite Z.add_0_r. reflexivity.
  - change (fold_left Z.add l (acc + x) = acc + fold_left Z.add l x).
    rewrite IH.
    specialize (IH x).
    lia.
Qed.

Lemma zsum_114_app :
  forall l1 l2,
    zsum_114 (l1 ++ l2) = zsum_114 l1 + zsum_114 l2.
Proof.
  intros l1 l2.
  unfold zsum_114 at 1.
  rewrite fold_left_app.
  rewrite zsum_114_acc.
  unfold zsum_114 at 2.
  reflexivity.
Qed.

Lemma prefix_subarray_sum_single :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    prefix_subarray_sum_114 l i (i + 1) = Znth i l 0.
Proof.
  intros l i Hi.
  unfold prefix_subarray_sum_114.
  rewrite (sublist_single 0 i l) by lia.
  unfold zsum_114.
  simpl.
  lia.
Qed.

Lemma prefix_subarray_sum_snoc :
  forall (l : list Z) (lo i : Z),
    0 <= lo <= i ->
    i < Zlength l ->
    prefix_subarray_sum_114 l lo (i + 1) =
      prefix_subarray_sum_114 l lo i + Znth i l 0.
Proof.
  intros l lo i Hlo Hi.
  unfold prefix_subarray_sum_114.
  rewrite (sublist_split lo (i + 1) i l) by lia.
  rewrite zsum_114_app.
  rewrite (sublist_single 0 i l) by lia.
  unfold zsum_114.
  simpl.
  lia.
Qed.

Lemma MinSuffixSumPrefix_single :
  forall (l : list Z),
    1 <= Zlength l ->
    MinSuffixSumPrefix l 1 (Znth 0 l 0).
Proof.
  intros l Hlen.
  exists 0.
  repeat split; try lia.
  - change (prefix_suffix_sum_114 l 1 0) with (prefix_subarray_sum_114 l 0 1).
    symmetry.
    apply prefix_subarray_sum_single.
    lia.
  - intros lo' Hlo'.
    assert (lo' = 0) by lia.
    subst lo'.
    change (prefix_suffix_sum_114 l 1 0) with (prefix_subarray_sum_114 l 0 1).
    rewrite prefix_subarray_sum_single by lia.
    lia.
Qed.

Lemma MinSubarraySumPrefix_single :
  forall (l : list Z),
    1 <= Zlength l ->
    MinSubarraySumPrefix l 1 (Znth 0 l 0).
Proof.
  intros l Hlen.
  exists 0, 1.
  repeat split; try lia.
  - symmetry.
    apply prefix_subarray_sum_single.
    lia.
  - intros lo' hi' Hrange.
    assert (lo' = 0 /\ hi' = 1) by lia.
    destruct H as [-> ->].
    rewrite prefix_subarray_sum_single by lia.
    lia.
Qed.

Lemma min_suffix_prefix_step_neg_eq :
  forall (l : list Z) (i cur : Z),
    1 <= i ->
    i < Zlength l ->
    cur = min_suffix_prefix i l ->
    cur < 0 ->
    cur + Znth i l 0 = min_suffix_prefix (i + 1) l.
Proof.
  intros l i cur Hi Hi_lt Hcur Hneg.
  rewrite Hcur in Hneg.
  unfold min_suffix_prefix in Hneg.
  rewrite Hcur.
  unfold min_suffix_prefix.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
    by (rewrite Z2Nat.inj_add by lia; simpl; lia).
  destruct (Z.to_nat i) as [| n] eqn:Hi_nat.
  - apply (f_equal Z.of_nat) in Hi_nat.
    simpl in Hi_nat.
    rewrite Z2Nat.id in Hi_nat by lia.
    lia.
  - assert (Hi_eq : i = Z.of_nat (S n)).
    {
      apply (f_equal Z.of_nat) in Hi_nat.
      rewrite Z2Nat.id in Hi_nat by lia.
      exact Hi_nat.
    }
    destruct n as [| m].
    + rewrite Hi_eq.
      simpl in Hneg |- *.
      destruct (Z.ltb (Znth 0 l 0) 0) eqn:Hltb.
      * reflexivity.
      * apply Z.ltb_ge in Hltb. lia.
    + rewrite Hi_eq.
      change (min_suffix_prefix_nat (S (S (S m))) l) with
        (if Z.ltb (min_suffix_prefix_nat (S (S m)) l) 0
         then min_suffix_prefix_nat (S (S m)) l + Znth (Z.of_nat (S (S m))) l 0
         else Znth (Z.of_nat (S (S m))) l 0).
      destruct (Z.ltb (min_suffix_prefix_nat (S (S m)) l) 0) eqn:Hltb.
      * reflexivity.
      * apply Z.ltb_ge in Hltb. lia.
Qed.

Lemma min_suffix_prefix_step_nonneg_eq :
  forall (l : list Z) (i cur : Z),
    1 <= i ->
    i < Zlength l ->
    cur = min_suffix_prefix i l ->
    0 <= cur ->
    Znth i l 0 = min_suffix_prefix (i + 1) l.
Proof.
  intros l i cur Hi Hi_lt Hcur Hnonneg.
  rewrite Hcur in Hnonneg.
  unfold min_suffix_prefix in Hnonneg.
  unfold min_suffix_prefix.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
    by (rewrite Z2Nat.inj_add by lia; simpl; lia).
  destruct (Z.to_nat i) as [| n] eqn:Hi_nat.
  - apply (f_equal Z.of_nat) in Hi_nat.
    simpl in Hi_nat.
    rewrite Z2Nat.id in Hi_nat by lia.
    lia.
  - assert (Hi_eq : i = Z.of_nat (S n)).
    {
      apply (f_equal Z.of_nat) in Hi_nat.
      rewrite Z2Nat.id in Hi_nat by lia.
      exact Hi_nat.
    }
    destruct n as [| m].
    + rewrite Hi_eq.
      simpl in Hnonneg |- *.
      destruct (Z.ltb (Znth 0 l 0) 0) eqn:Hltb.
      * apply Z.ltb_lt in Hltb. lia.
      * reflexivity.
    + rewrite Hi_eq.
      change (min_suffix_prefix_nat (S (S (S m))) l) with
        (if Z.ltb (min_suffix_prefix_nat (S (S m)) l) 0
         then min_suffix_prefix_nat (S (S m)) l + Znth (Z.of_nat (S (S m))) l 0
         else Znth (Z.of_nat (S (S m))) l 0).
      destruct (Z.ltb (min_suffix_prefix_nat (S (S m)) l) 0) eqn:Hltb.
      * apply Z.ltb_lt in Hltb. lia.
      * reflexivity.
Qed.

Lemma MinSuffixSumPrefix_step_nonneg :
  forall (l : list Z) (i cur : Z),
    1 <= i ->
    i < Zlength l ->
    0 <= cur ->
    MinSuffixSumPrefix l i cur ->
    MinSuffixSumPrefix l (i + 1) (Znth i l 0).
Proof.
  intros l i cur Hi Hi_lt Hcur_nonneg Hpref.
  exists i.
  repeat split; try lia.
  - change (prefix_suffix_sum_114 l (i + 1) i) with (prefix_subarray_sum_114 l i (i + 1)).
    symmetry.
    apply prefix_subarray_sum_single.
    lia.
  - intros lo' Hlo'.
    destruct (Z_lt_ge_dec lo' i) as [Hlt | Hge].
    + change (prefix_suffix_sum_114 l (i + 1) lo') with (prefix_subarray_sum_114 l lo' (i + 1)).
      rewrite prefix_subarray_sum_snoc by lia.
      destruct Hpref as [lo [Hlo_nonneg [Hlo_lt [Hsum_old Hmin_old]]]].
      specialize (Hmin_old lo' ltac:(lia)).
      assert (0 <= prefix_suffix_sum_114 l i lo').
      { rewrite Hsum_old in Hmin_old. lia. }
      change (prefix_suffix_sum_114 l i lo') with (prefix_subarray_sum_114 l lo' i) in H.
      lia.
    + assert (lo' = i) by lia.
      subst lo'.
      change (prefix_suffix_sum_114 l (i + 1) i) with (prefix_subarray_sum_114 l i (i + 1)).
      rewrite prefix_subarray_sum_single by lia.
      lia.
Qed.

Lemma MinSuffixSumPrefix_step_neg :
  forall (l : list Z) (i cur : Z),
    1 <= i ->
    i < Zlength l ->
    cur < 0 ->
    MinSuffixSumPrefix l i cur ->
    MinSuffixSumPrefix l (i + 1) (cur + Znth i l 0).
Proof.
  intros l i cur Hi Hi_lt Hcur_neg Hpref.
  destruct Hpref as [lo [Hlo_nonneg [Hlo_lt [Hsum_old Hmin_old]]]].
  exists lo.
  repeat split; try lia.
  - change (prefix_suffix_sum_114 l (i + 1) lo) with (prefix_subarray_sum_114 l lo (i + 1)).
    rewrite prefix_subarray_sum_snoc by lia.
    change (prefix_suffix_sum_114 l i lo) with (prefix_subarray_sum_114 l lo i) in Hsum_old.
    rewrite <- Hsum_old.
    lia.
  - intros lo' Hlo'.
    destruct (Z_lt_ge_dec lo' i) as [Hlt | Hge].
    + change (prefix_suffix_sum_114 l (i + 1) lo') with (prefix_subarray_sum_114 l lo' (i + 1)).
      rewrite prefix_subarray_sum_snoc by lia.
      specialize (Hmin_old lo' ltac:(lia)).
      change (prefix_suffix_sum_114 l i lo) with (prefix_subarray_sum_114 l lo i) in Hsum_old.
      change (prefix_suffix_sum_114 l i lo') with (prefix_subarray_sum_114 l lo' i) in Hmin_old.
      rewrite Hsum_old in Hmin_old.
      lia.
    + assert (lo' = i) by lia.
      subst lo'.
      change (prefix_suffix_sum_114 l (i + 1) i) with (prefix_subarray_sum_114 l i (i + 1)).
      rewrite prefix_subarray_sum_single by lia.
      lia.
Qed.

Lemma MinSubarraySumPrefix_step_keep :
  forall (l : list Z) (i ans cur : Z),
    MinSubarraySumPrefix l i ans ->
    MinSuffixSumPrefix l (i + 1) cur ->
    ans <= cur ->
    MinSubarraySumPrefix l (i + 1) ans.
Proof.
  intros l i ans cur Hsub Hsuffix Hle.
  destruct Hsub as [lo [hi [Hlo_nonneg [Hlo_lt [Hhi_le [Hsum Hmin]]]]]].
  exists lo, hi.
  repeat split; try lia; try exact Hsum.
  intros lo' hi' Hrange'.
  destruct (Z_lt_ge_dec hi' (i + 1)) as [Hlt | Hge].
  - apply Hmin. lia.
  - assert (hi' = i + 1) by lia.
    subst hi'.
    destruct Hsuffix as [s [Hs_nonneg [Hs_lt [Hs_sum Hs_min]]]].
    specialize (Hs_min lo' ltac:(lia)).
    change (prefix_suffix_sum_114 l (i + 1) lo') with (prefix_subarray_sum_114 l lo' (i + 1)) in Hs_min.
    lia.
Qed.

Lemma MinSubarraySumPrefix_step_new :
  forall (l : list Z) (i ans cur : Z),
    MinSubarraySumPrefix l i ans ->
    MinSuffixSumPrefix l (i + 1) cur ->
    cur < ans ->
    MinSubarraySumPrefix l (i + 1) cur.
Proof.
  intros l i ans cur Hsub Hsuffix Hlt.
  destruct Hsub as [old_lo [old_hi [Hold_lo_nonneg [Hold_lo_lt [Hold_hi_le [Hold_sum Hold_min]]]]]].
  destruct Hsuffix as [lo [Hlo_nonneg [Hlo_lt [Hlo_sum Hlo_min]]]].
  exists lo, (i + 1).
  repeat split; try lia.
  - exact Hlo_sum.
  - intros lo' hi' Hrange'.
    destruct (Z_lt_ge_dec hi' (i + 1)) as [Hhi_lt | Hhi_ge].
    + specialize (Hold_min lo' hi' ltac:(lia)).
      lia.
    + assert (hi' = i + 1) by lia.
      subst hi'.
      specialize (Hlo_min lo' ltac:(lia)).
      change (prefix_suffix_sum_114 l (i + 1) lo') with (prefix_subarray_sum_114 l lo' (i + 1)) in Hlo_min.
      exact Hlo_min.
Qed.

Lemma MinSubarraySumPrefix_problem_114_spec :
  forall (l : list Z) (ans : Z),
    MinSubarraySumPrefix l (Zlength l) ans ->
    problem_114_spec l ans.
Proof.
  intros l ans Hmin.
  destruct Hmin as [lo [hi [Hlo_nonneg [Hlo_lt [Hhi_le [Hsum Hbound]]]]]].
  split.
  - exists (sublist lo hi l).
    split.
    + intro Hnil.
      assert (0 < Zlength (sublist lo hi l)).
      { rewrite Zlength_sublist by lia. lia. }
      rewrite Hnil in H.
      rewrite Zlength_nil in H.
      lia.
    + split.
      * exists (sublist 0 lo l), (sublist hi (Zlength l) l).
        rewrite <- (sublist_self l (Zlength l)) at 1 by reflexivity.
        rewrite (sublist_split 0 (Zlength l) hi l) by lia.
        rewrite (sublist_split 0 hi lo l) by lia.
        rewrite app_assoc.
        reflexivity.
      * unfold prefix_subarray_sum_114 in Hsum.
        unfold list_sum.
        unfold zsum_114 in Hsum.
        symmetry.
        exact Hsum.
  - intros sub_array Hne [prefix [suffix Heq]].
    subst l.
    specialize (Hbound (Zlength prefix) (Zlength prefix + Zlength sub_array)).
    assert (Hrange' :
      0 <= Zlength prefix /\
      Zlength prefix < Zlength prefix + Zlength sub_array /\
      Zlength prefix + Zlength sub_array <=
        Zlength (prefix ++ sub_array ++ suffix)).
    {
      rewrite !Zlength_app.
      pose proof (Zlength_nonneg prefix).
      pose proof (Zlength_nonneg suffix).
      assert (0 < Zlength sub_array).
      { destruct sub_array as [| x sub_array'].
        - contradiction.
        - rewrite Zlength_cons.
          pose proof (Zlength_nonneg sub_array').
          lia.
      }
      lia.
    }
    specialize (Hbound Hrange').
    unfold prefix_subarray_sum_114 in Hbound.
    replace (sublist (Zlength prefix) (Zlength prefix + Zlength sub_array)
               (prefix ++ sub_array ++ suffix)) with sub_array in Hbound.
    + unfold list_sum.
      unfold zsum_114 in Hbound.
      exact Hbound.
    + rewrite (sublist_split_app_r (Zlength prefix)
               (Zlength prefix + Zlength sub_array)
               (Zlength prefix) prefix (sub_array ++ suffix)).
      * replace (Zlength prefix - Zlength prefix) with 0 by lia.
        replace (Zlength prefix + Zlength sub_array - Zlength prefix)
          with (Zlength sub_array) by lia.
        rewrite sublist_app_exact1.
        reflexivity.
      * reflexivity.
      * lia.
Qed.
