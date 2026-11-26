Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.ZArith.Wf_Z.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Sorted.
Require Import Coq.Logic.Classical.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import p096_count_up_to.

Import ListNotations.
Local Open Scope Z_scope.

Lemma Znth_In_range :
  forall (l : list Z) i d,
    0 <= i < Zlength l ->
    In (Znth i l d) l.
Proof.
  intros l i d Hi.
  unfold Znth.
  apply nth_In.
  rewrite Zlength_correct in Hi.
  apply Nat2Z.inj_lt.
  rewrite Z2Nat.id by lia.
  lia.
Qed.

Lemma count_up_to_state_Znth_prime :
  forall i result k,
    count_up_to_state i result ->
    0 <= k < Zlength result ->
    2 <= Znth k result 0 < i /\ prime (Znth k result 0).
Proof.
  intros i result k Hstate Hk.
  unfold count_up_to_state in Hstate.
  destruct Hstate as (_ & _ & Hin & _).
  apply Hin.
  apply Znth_In_range; exact Hk.
Qed.

Lemma count_up_to_state_nil_2 :
  count_up_to_state 2 nil.
Proof.
  unfold count_up_to_state.
  split; [lia|].
  split; [rewrite Zlength_nil; lia|].
  split.
  - intros p Hp; contradiction.
  - split.
    + intros p Hp Hprime; lia.
    + split; constructor.
Qed.

Lemma prime_test_state_step_zero :
  forall candidate result j isp,
    0 <= j < Zlength result ->
    Znth j result 0 <= candidate / Znth j result 0 ->
    candidate mod Znth j result 0 = 0 ->
    prime_test_state candidate result j isp ->
    prime_test_state candidate result (j + 1) 0.
Proof.
  intros candidate result j isp Hj Hle Hmod Hstate.
  unfold prime_test_state in *.
  destruct Hstate as ((Hj0 & Hjlen) & _).
  repeat split; try lia.
  intros _.
  exists j.
  replace (j + 1) with (Z.succ j) by lia.
  repeat split; try lia.
Qed.

Lemma prime_test_state_init :
  forall candidate result,
    prime_test_state candidate result 0 1.
Proof.
  intros candidate result.
  unfold prime_test_state.
  split.
  - pose proof (Zlength_nonneg result); lia.
  - split; [lia|].
    split.
    + intros _ k Hk _; lia.
    + intros H; lia.
Qed.

Lemma Zlength_zero_nil :
  forall (l : list Z),
    Zlength l = 0 ->
    l = nil.
Proof.
  intros l Hlen.
  destruct l as [|x xs]; auto.
  rewrite Zlength_cons in Hlen.
  pose proof (Zlength_nonneg xs).
  lia.
Qed.

Lemma count_up_to_state_empty_append :
  forall i result,
    2 <= i ->
    Zlength result = 0 ->
    count_up_to_state i result ->
    count_up_to_state (i + 1) (result ++ cons i nil).
Proof.
  intros i result Hi Hlen Hstate.
  pose proof Hstate as Hstate_copy.
  unfold count_up_to_state in Hstate_copy.
  destruct Hstate_copy as (_ & _ & _ & Hcomplete & _).
  assert (result = nil) as -> by (apply Zlength_zero_nil; exact Hlen).
  assert (i = 2) as ->.
  {
    destruct (Z_lt_ge_dec 2 i) as [Hlt | Hge]; [|lia].
    specialize (Hcomplete 2 ltac:(lia) prime_2).
    contradiction.
  }
  simpl.
  unfold count_up_to_state.
  split; [lia|].
  split; [rewrite Zlength_cons, Zlength_nil; lia|].
  split.
  - intros p Hp.
    simpl in Hp; destruct Hp as [Hp | []]; subst p.
    split; [lia|exact prime_2].
  - split.
    + intros p Hp Hprime.
      assert (p = 2) by lia.
      subst; simpl; auto.
    + split.
      * constructor; constructor.
      * constructor; simpl; auto; constructor.
Qed.

Lemma prime_test_state_step_keep :
  forall candidate result j isp,
    0 <= j < Zlength result ->
    candidate mod Znth j result 0 <> 0 ->
    prime_test_state candidate result j isp ->
    prime_test_state candidate result (j + 1) isp.
Proof.
  intros candidate result j isp Hj Hmod Hstate.
  unfold prime_test_state in *.
  destruct Hstate as ((Hj0 & Hjlen) & Hisp & Hnonzero & Hzero).
  repeat split; try lia.
  - intros Hisp_nonzero k Hk Hle.
    assert (k < j \/ k = j) as [Hlt | ->] by lia.
    + apply Hnonzero; try lia; exact Hle.
    + exact Hmod.
  - intros Hisp_zero.
    destruct (Hzero Hisp_zero) as (k & Hk & Hle & Hmodk).
    exists k.
    repeat split; try lia; assumption.
Qed.

Lemma In_Znth_range :
  forall (l : list Z) x d,
    In x l ->
    exists k, 0 <= k < Zlength l /\ Znth k l d = x.
Proof.
  intros l x d Hin.
  destruct (In_nth l x d Hin) as (n & Hn & Hnth).
  exists (Z.of_nat n).
  split.
  - rewrite Zlength_correct.
    lia.
  - unfold Znth.
    rewrite Nat2Z.id.
    exact Hnth.
Qed.

Lemma sorted_hdrel_nth_lt :
  forall a l n d,
    Sorted Z.lt l ->
    HdRel Z.lt a l ->
    (n < length l)%nat ->
    a < nth n l d.
Proof.
  intros a l; revert a.
  induction l as [|b tl IH]; intros a n d Hsort Hhd Hn; simpl in Hn; [lia|].
  destruct n as [|n].
  - apply HdRel_inv in Hhd; exact Hhd.
  - apply Sorted_inv in Hsort as [Htl_sort Hbtl].
    apply HdRel_inv in Hhd.
    assert ((n < length tl)%nat) as Hn' by lia.
    specialize (IH b n d Htl_sort Hbtl Hn').
    eapply Z.lt_trans; eauto.
Qed.

Lemma Sorted_Zlt_nth_lt :
  forall l n m d,
    Sorted Z.lt l ->
    (n < m)%nat ->
    (m < length l)%nat ->
    nth n l d < nth m l d.
Proof.
  induction l as [|a tl IH]; intros n m d Hsort Hnm Hm; simpl in Hm; [lia|].
  apply Sorted_inv in Hsort as [Htl_sort Ha].
  destruct n as [|n], m as [|m]; simpl in *; try lia.
  - apply sorted_hdrel_nth_lt; try assumption; lia.
  - apply IH; try assumption; lia.
Qed.

Lemma Sorted_Zlt_Znth_lt :
  forall l k j d,
    Sorted Z.lt l ->
    0 <= k < j ->
    j < Zlength l ->
    Znth k l d < Znth j l d.
Proof.
  intros l k j d Hsort Hkj Hj.
  unfold Znth.
  apply Sorted_Zlt_nth_lt.
  - exact Hsort.
  - apply Z2Nat.inj_lt; lia.
  - apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite Zlength_correct in Hj.
    lia.
Qed.

Lemma Sorted_Zlt_Znth_ge :
  forall l k j d,
    Sorted Z.lt l ->
    0 <= j <= k ->
    k < Zlength l ->
    Znth j l d <= Znth k l d.
Proof.
  intros l k j d Hsort Hjk Hk.
  destruct (Z.eq_dec j k) as [-> | Hneq].
  - lia.
  - assert (Znth j l d < Znth k l d) by
      (apply Sorted_Zlt_Znth_lt; try assumption; lia).
    lia.
Qed.

Lemma prime_divisor_self :
  forall d,
    2 <= d ->
    exists p, prime p /\ 2 <= p <= d /\ (p | d).
Proof.
  intros d Hd.
  refine (Zlt_lower_bound_ind
            (fun d => exists p, prime p /\ 2 <= p <= d /\ (p | d))
            2 _ d Hd).
  intros x IH Hx_ge.
  destruct (classic (prime x)) as [Hprime | Hnot].
  - exists x. split; [exact Hprime|]. split; [lia|apply Z.divide_refl].
  - destruct (not_prime_divide x ltac:(lia) Hnot) as (q & (Hq1 & Hqx) & Hqdiv).
    destruct (IH q ltac:(lia)) as (p & Hp & Hpbd & Hpdivq).
    exists p.
    split; [exact Hp|].
    split; [lia|].
    eapply Z.divide_trans; eauto.
Qed.

Lemma composite_has_small_prime_divisor :
  forall i,
    2 <= i ->
    ~ prime i ->
    exists p, prime p /\ 2 <= p < i /\ (p | i) /\ p <= i / p.
Proof.
  intros i Hi Hnot.
  destruct (not_prime_divide i ltac:(lia) Hnot) as (d & (Hd1 & Hdi) & Hddiv).
  assert (0 < d) by lia.
  destruct Hddiv as (q & Hqeq).
  assert (i = d * q) as Hi_dq by (rewrite Hqeq; ring).
  assert (1 < q).
  {
    assert (0 < q).
    {
      destruct (Z_lt_ge_dec q 1) as [Hqle | Hqge]; [|lia].
      assert (d * q < d * 1) by (apply Z.mul_lt_mono_pos_l; lia).
      lia.
    }
    destruct (Z.eq_dec q 1); subst; lia.
  }
  destruct (Z_le_dec d q) as [Hdq | Hqd].
  - destruct (prime_divisor_self d ltac:(lia)) as (p & Hp & Hpbd & Hpdivd).
    exists p.
    split; [exact Hp|].
    split; [lia|].
    split.
    + eapply Z.divide_trans; [exact Hpdivd|]. exists q. lia.
    + apply Z.div_le_lower_bound; [lia|].
      assert (p * p <= d * q).
      { apply Z.mul_le_mono_nonneg; lia. }
      lia.
  - destruct (prime_divisor_self q ltac:(lia)) as (p & Hp & Hpbd & Hpdivq).
    exists p.
    split; [exact Hp|].
    split; [lia|].
    split.
    + destruct Hpdivq as (r & Hr).
      exists (d * r). lia.
    + apply Z.div_le_lower_bound; [lia|].
      assert (p * p <= d * q).
      { apply Z.mul_le_mono_nonneg; lia. }
      lia.
Qed.

Lemma Sorted_Zlt_app_last :
  forall l x,
    Sorted Z.lt l ->
    (forall y, In y l -> y < x) ->
    Sorted Z.lt (l ++ x :: nil).
Proof.
  induction l as [|a tl IH]; intros x Hsort Hall; simpl.
  - constructor; constructor.
  - apply Sorted_inv in Hsort as [Htl_sort Ha].
    constructor.
    + apply IH; auto.
      intros y Hy; apply Hall; right; exact Hy.
    + destruct tl as [|b tl'].
      * constructor. apply Hall; simpl; auto.
      * constructor.
        apply HdRel_inv in Ha.
        exact Ha.
Qed.

Lemma NoDup_app_last :
  forall (l : list Z) x,
    NoDup l ->
    ~ In x l ->
    NoDup (l ++ x :: nil).
Proof.
  induction l as [|a tl IH]; intros x Hnd Hnot; simpl.
  - constructor; [intro H; contradiction|constructor].
  - inversion Hnd; subst.
    constructor.
    + intro Hin.
      apply in_app_or in Hin as [Hin | [Hin | []]]; subst.
      * contradiction.
      * apply Hnot; simpl; auto.
    + apply IH; auto.
      intro Hin; apply Hnot; simpl; auto.
Qed.

Lemma count_up_to_state_append_prime :
  forall i result,
    count_up_to_state i result ->
    prime i ->
    count_up_to_state (i + 1) (result ++ i :: nil).
Proof.
  intros i result Hstate Hprime.
  unfold count_up_to_state in *.
  destruct Hstate as (Hi & Hlen & Hall & Hcomplete & Hsorted & Hnodup).
  split.
  - lia.
  - split.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + split.
      * intros q Hq.
        apply in_app_or in Hq as [Hq | [Hq | []]]; subst.
        -- destruct (Hall q Hq) as (Hqrng & Hqprime).
           split; [lia|exact Hqprime].
        -- split; [lia|exact Hprime].
      * split.
        -- intros q Hq Hqprime.
           assert (q < i \/ q = i) as [Hlt | ->] by lia.
           ++ apply in_or_app; left. apply Hcomplete; lia || assumption.
           ++ apply in_or_app; right; simpl; auto.
        -- split.
           ++ apply Sorted_Zlt_app_last; auto.
              intros y Hy.
              specialize (Hall y Hy); lia.
           ++ apply NoDup_app_last; auto.
              intro Hin.
              specialize (Hall i Hin); lia.
Qed.

Lemma count_up_to_state_skip_not_prime :
  forall i result,
    count_up_to_state i result ->
    ~ prime i ->
    count_up_to_state (i + 1) result.
Proof.
  intros i result Hstate Hnot.
  unfold count_up_to_state in *.
  destruct Hstate as (Hi & Hlen & Hall & Hcomplete & Hsorted & Hnodup).
  split.
  - lia.
  - split.
    + lia.
    + split.
      * intros q Hq.
        destruct (Hall q Hq) as (Hqrng & Hqprime).
        split; [lia|exact Hqprime].
      * split.
        -- intros q Hq Hqprime.
           assert (q < i \/ q = i) as [Hlt | ->] by lia.
           ++ apply Hcomplete; lia || assumption.
           ++ contradiction.
        -- split; assumption.
Qed.

Lemma prime_test_state_zero_not_prime :
  forall i result j,
    count_up_to_state i result ->
    prime_test_state i result j 0 ->
    ~ prime i.
Proof.
  intros i result j Hcount Htest Hprime.
  unfold prime_test_state in Htest.
  destruct Htest as ((Hj0 & Hjlen) & _ & _ & Hzero).
  destruct (Hzero eq_refl) as (k & Hk & _ & Hmod).
  pose proof (count_up_to_state_Znth_prime i result k Hcount ltac:(lia)) as (Hzrng & Hzprime).
  apply Zmod_divide in Hmod; [|lia].
  pose proof (prime_div_prime (Znth k result 0) i Hzprime Hprime Hmod).
  lia.
Qed.

Lemma prime_test_state_done_prime :
  forall i result j isp,
    count_up_to_state i result ->
    prime_test_state i result j isp ->
    isp <> 0 ->
    j >= Zlength result ->
    prime i.
Proof.
  intros i result j isp Hcount Htest Hisp Hjdone.
  destruct (classic (prime i)) as [Hprime | Hnot]; [exact Hprime|].
  destruct Hcount as (Hi & Hlen & Hall & Hcomplete & Hsorted & Hnodup).
  destruct (composite_has_small_prime_divisor i Hi Hnot)
    as (p & Hpprime & Hpbd & Hpdiv & Hple).
  assert (Hin : In p result) by (apply Hcomplete; lia || assumption).
  destruct (In_Znth_range result p 0 Hin) as (k & Hk & Hkval).
  unfold prime_test_state in Htest.
  destruct Htest as (_ & _ & Hnonzero & _).
  specialize (Hnonzero Hisp k ltac:(lia)).
  rewrite Hkval in Hnonzero.
  apply Hnonzero in Hple.
  exfalso.
  apply Hple.
  apply Zdivide_mod; exact Hpdiv.
Qed.

Lemma prime_test_state_stop_prime :
  forall i result j isp,
    count_up_to_state i result ->
    prime_test_state i result j isp ->
    isp <> 0 ->
    0 <= j < Zlength result ->
  Znth j result 0 > i / Znth j result 0 ->
    prime i.
Proof.
  intros i result j isp Hcount Htest Hisp Hj Hstop.
  destruct (classic (prime i)) as [Hprime | Hnot]; [exact Hprime|].
  pose proof Hcount as Hcount_all.
  destruct Hcount as (Hi & Hlen & Hall & Hcomplete & Hsorted & Hnodup).
  destruct (composite_has_small_prime_divisor i Hi Hnot)
    as (p & Hpprime & Hpbd & Hpdiv & Hple).
  assert (Hin : In p result) by (apply Hcomplete; lia || assumption).
  destruct (In_Znth_range result p 0 Hin) as (k & Hk & Hkval).
  assert (k < j).
  {
    destruct (Z_lt_ge_dec k j) as [Hlt | Hge]; [exact Hlt|].
    pose proof (Sorted_Zlt_Znth_ge result k j 0 Hsorted ltac:(lia) ltac:(lia)) as Hjk.
    rewrite Hkval in Hjk.
    pose proof (count_up_to_state_Znth_prime i result j Hcount_all Hj) as (Hzj_rng & _).
    assert (0 < Znth j result 0) by lia.
    assert (i / p <= i / Znth j result 0).
    { apply Z.div_le_compat_l; lia. }
    lia.
  }
  unfold prime_test_state in Htest.
  destruct Htest as (_ & _ & Hnonzero & _).
  specialize (Hnonzero Hisp k ltac:(lia)).
  rewrite Hkval in Hnonzero.
  apply Hnonzero in Hple.
  exfalso.
  apply Hple.
  apply Zdivide_mod; exact Hpdiv.
Qed.

Lemma problem_96_spec_nil_le_2 :
  forall n,
    0 <= n ->
    n <= 2 ->
    problem_96_spec n nil.
Proof.
  intros n Hn0 Hn2.
  unfold problem_96_spec.
  split; [assumption|].
  split.
  - intros q Hq; contradiction.
  - split.
    + intros q Hq _; lia.
    + split; constructor.
Qed.

Lemma count_up_to_state_to_problem_96_spec :
  forall n result,
    count_up_to_state n result ->
    problem_96_spec n result.
Proof.
  intros n result Hstate.
  unfold count_up_to_state in Hstate.
  unfold problem_96_spec.
  destruct Hstate as (Hn & _ & Hall & Hcomplete & Hsorted & Hnodup).
  split; [lia|].
  split; [exact Hall|].
  split; [exact Hcomplete|].
  split; assumption.
Qed.
