Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.proof_20260716_15292623420_p075_is_multiply_prime Require Import p075_is_multiply_prime_goal.
From SimpleC.EE.CAV.proof_20260716_15292623420_p075_is_multiply_prime Require Import p075_is_multiply_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p075_is_multiply_prime.
Local Open Scope sac.

Lemma proof_of_is_multiply_prime_entail_wit_1_split_goal_1 : is_multiply_prime_entail_wit_1_split_goal_1.
Proof.
  intros.
  unfold mp_outer_inv.
  split; [lia |].
  exists (@nil Z).
  split.
  - constructor.
  - split.
    + reflexivity.
    + split.
      * destruct a_pre; reflexivity.
      * intros k Hk.
        lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_1 : is_multiply_prime_entail_wit_1.
Proof.
  left.
  pre_process.
  assert (Hmp : mp_outer_inv a_pre 2 a_pre 0).
  { exact (proof_of_is_multiply_prime_entail_wit_1_split_goal_1 a_pre PreH1 PreH2 PreH3). }
  entailer!.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_1_split_goal_1 : is_multiply_prime_entail_wit_3_1_split_goal_1.
Proof.
  intros a_pre num_2 a_2 i_2 num i a
    Hmod Ha_lo Ha_hi Hi_lo Hi_hi Hnum_lo Hsum Hinv0
    Hloop Hi2_lo Hi2_hi Ha2_lo Ha2_hi Hnum2_lo Hsum2 Hinv1
    Hpre Hpre2 Hpre100.
  unfold mp_outer_inv in *.
  destruct Hinv0 as [Ha2 [l [Hlprime [Hllen [Hprod Hinv]]]]].
  split; [assumption |].
  exists l.
  repeat split; try assumption.
  intros k Hk.
  assert (k < i \/ k = i) by lia.
  destruct H as [Hlt | ->].
  - apply Hinv; lia.
  - left; assumption.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_1 : is_multiply_prime_entail_wit_3_1.
Proof.
  left.
  pre_process.
  assert (Hmp : mp_outer_inv a_pre (i + 1) a num).
  {
    exact (proof_of_is_multiply_prime_entail_wit_3_1_split_goal_1
      a_pre num_2 a_2 i_2 num i a
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
      PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
      PreH17 PreH18 PreH19).
  }
  entailer!.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_2_split_goal_1 : is_multiply_prime_entail_wit_3_2_split_goal_1.
Proof.
  intros a_pre num_2 a_2 i_2 num i a
    Hle Hmod Ha_lo Ha_hi Hi_lo Hi_hi Hnum_lo Hsum Hinv0
    Hloop Hi2_lo Hi2_hi Ha2_lo Ha2_hi Hnum2_lo Hsum2 Hinv1
    Hpre Hpre2 Hpre100.
  unfold mp_outer_inv in *.
  destruct Hinv0 as [Ha2 [l [Hlprime [Hllen [Hprod Hinv]]]]].
  split; [assumption |].
  exists l.
  repeat split; try assumption.
  intros k Hk.
  assert (k < i \/ k = i) by lia.
  destruct H as [Hlt | ->].
  - apply Hinv; lia.
  - right; lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_2 : is_multiply_prime_entail_wit_3_2.
Proof.
  left.
  pre_process.
  assert (Hmp : mp_outer_inv a_pre (i + 1) a num).
  {
    exact (proof_of_is_multiply_prime_entail_wit_3_2_split_goal_1
      a_pre num_2 a_2 i_2 num i a
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
      PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
      PreH18 PreH19 PreH20).
  }
  entailer!.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_1 : is_multiply_prime_entail_wit_4_split_goal_1.
Proof.
  intros a_pre num a i num_2 i_2 a_2
    Hgt Hmod Ha2_lo Ha2_hi Hi2_lo Hi2_hi Hnum2_lo Hsum2 Hinv0
    Hloop Hi_lo Hi_hi Ha_lo Ha_hi Hnum_lo Hsum Hinv1
    Hpre Hpre2 Hpre100.
  unfold mp_outer_inv in *.
  destruct Hinv0 as [Ha_ge [l [Hlprime [Hllen [Hprod Hinv]]]]].
  assert (Hi_prime : prime i_2).
  {
    apply prime_alt.
    split; [lia |].
    intros d Hd Hdiv.
    assert (Hdlt : d < a_2) by lia.
    assert (Hrem_or := Hinv d).
    specialize (Hrem_or ltac:(lia)).
    assert (Z.rem a_2 d = 0).
    {
      destruct Hdiv as [q Hq].
      assert (Hquot : a_2 = i_2 * (a_2 ÷ i_2)).
      {
        apply Z.quot_exact; lia.
      }
      assert (Hdiva : (d | a_2)).
      {
        exists (q * (a_2 ÷ i_2)).
        nia.
      }
      apply Z.rem_divide; [lia | exact Hdiva].
    }
    destruct Hrem_or as [Hrem | Hage].
    - lia.
    - lia.
  }
  assert (Hquot : a_2 = i_2 * (a_2 ÷ i_2)).
  {
    apply Z.quot_exact; lia.
  }
  split.
  - nia.
  - exists (i_2 :: l).
    repeat split.
    + constructor; auto.
    + simpl. lia.
    + simpl. nia.
    + intros k Hk.
      destruct (Z_le_gt_dec (a_2 ÷ i_2) k) as [Hle | Hlt_quot].
      * right; exact Hle.
      * left.
        assert (Hrem_nonzero_or := Hinv k).
        specialize (Hrem_nonzero_or ltac:(lia)).
        destruct Hrem_nonzero_or as [Hrem_nonzero | Hage].
        -- destruct (Z.eq_dec (Z.rem (a_2 ÷ i_2) k) 0) as [Hremq | Hremq]; [| exact Hremq].
           assert (Hdivq : (k | (a_2 ÷ i_2))).
           {
             apply Z.rem_divide; lia.
           }
           destruct Hdivq as [t Ht].
           assert (Hdiva : (k | a_2)).
           {
             exists (i_2 * t).
             nia.
           }
           apply Z.rem_divide in Hdiva; [lia | lia].
        -- lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_2 : is_multiply_prime_entail_wit_4_split_goal_2.
Proof.
  intros a_pre num a i num_2 i_2 a_2
    Hgt Hmod Ha2_lo Ha2_hi Hi2_lo Hi2_hi Hnum2_lo Hsum2 Hinv0
    Hloop Hi_lo Hi_hi Ha_lo Ha_hi Hnum_lo Hsum Hinv1
    Hpre Hpre2 Hpre100.
  assert (Hquot : a_2 = i_2 * (a_2 ÷ i_2)).
  {
    apply Z.quot_exact; lia.
  }
  nia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_3 : is_multiply_prime_entail_wit_4_split_goal_3.
Proof.
  intros a_pre num a i num_2 i_2 a_2
    Hgt Hmod Ha2_lo Ha2_hi Hi2_lo Hi2_hi Hnum2_lo Hsum2 Hinv0
    Hloop Hi_lo Hi_hi Ha_lo Ha_hi Hnum_lo Hsum Hinv1
    Hpre Hpre2 Hpre100.
  assert (Hquot : a_2 = i_2 * (a_2 ÷ i_2)).
  {
    apply Z.quot_exact; lia.
  }
  nia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_4 : is_multiply_prime_entail_wit_4_split_goal_4.
Proof.
  intros a_pre num a i num_2 i_2 a_2
    Hgt Hmod Ha2_lo Ha2_hi Hi2_lo Hi2_hi Hnum2_lo Hsum2 Hinv0
    Hloop Hi_lo Hi_hi Ha_lo Ha_hi Hnum_lo Hsum Hinv1
    Hpre Hpre2 Hpre100.
  assert (Hquot : a_2 = i_2 * (a_2 ÷ i_2)).
  {
    apply Z.quot_exact; lia.
  }
  nia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4 : is_multiply_prime_entail_wit_4.
Proof.
  left.
  pre_process.
  assert (Hmp : mp_outer_inv a_pre i_2 (a_2 ÷ i_2) (num_2 + 1)).
  {
    exact (proof_of_is_multiply_prime_entail_wit_4_split_goal_1
      a_pre num a i num_2 i_2 a_2
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
      PreH20).
  }
  assert (Hsum' : ((num_2 + 1) + (a_2 ÷ i_2) <= a_pre)).
  {
    exact (proof_of_is_multiply_prime_entail_wit_4_split_goal_2
      a_pre num a i num_2 i_2 a_2
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
      PreH20).
  }
  assert (Hquo_hi : (a_2 ÷ i_2) <= a_pre).
  {
    exact (proof_of_is_multiply_prime_entail_wit_4_split_goal_3
      a_pre num a i num_2 i_2 a_2
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
      PreH20).
  }
  assert (Hquo_lo : (a_2 ÷ i_2) >= 2).
  {
    exact (proof_of_is_multiply_prime_entail_wit_4_split_goal_4
      a_pre num a i num_2 i_2 a_2
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
      PreH20).
  }
  entailer!.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_1_split_goal_1 : is_multiply_prime_return_wit_1_split_goal_1.
Proof.
  intros a_pre num a i Hnum Hsquare Hi_lo Hi_hi Ha_lo Ha_hi Hnum_lo Hsum Hinv Hpre Hpre2 Hpre100.
  unfold problem_75_spec_z.
  split.
  - intros Hfalse.
    lia.
  - intros [p1 [p2 [p3 [Hp1 [Hp2 [Hp3 Heq]]]]]].
    unfold mp_outer_inv in Hinv.
    destruct Hinv as [_ [l [Hlprime [Hllen [Hprod Hnofac]]]]].
    assert (Hprime_a : prime a).
    {
      apply prime_alt.
      split; [lia |].
      intros d Hd Hdiv.
      destruct (Z_lt_ge_dec d i) as [Hdlt | Hdge].
      - specialize (Hnofac d ltac:(lia)).
        destruct Hnofac as [Hrem | Hage].
        + apply Z.rem_divide in Hdiv; [lia | lia].
        + lia.
      - destruct Hdiv as [q Hq].
        assert (Hqpos : 0 < q).
        {
          destruct (Z_le_gt_dec q 0); nia.
        }
        assert (Hqne1 : q <> 1) by (intro; subst; nia).
        assert (Hqge2 : 2 <= q) by lia.
        assert (Hqlt : q < i).
        {
          assert (a = d * q) by lia.
          nia.
        }
        specialize (Hnofac q ltac:(lia)).
        destruct Hnofac as [Hrem | Hage].
        + assert (Hdivq : (q | a)) by (exists d; nia).
          apply Z.rem_divide in Hdivq; [lia | lia].
        + nia.
    }
    assert (Hprod_ge_1 : forall l0, Forall prime l0 -> 1 <= list_prod l0).
    {
      intros l0 Hl0.
      induction Hl0; simpl; try lia.
      pose proof (prime_ge_2 _ H) as Hh.
      nia.
    }
    assert (Hlen1 :
      forall l0 a0 p,
        Forall prime l0 ->
        prime a0 ->
        list_prod l0 * a0 = p ->
        prime p ->
        length l0 = 0%nat).
    {
      intros l0.
      induction l0 as [|x xs IH]; intros a0 pp Hfor Hpa Heq0 Hpp.
      - reflexivity.
      - inversion Hfor as [|x' xs' Hx Hxs]; subst.
        assert (Hxdiv : (x | pp)%Z).
        {
          exists (list_prod xs * a0).
          simpl in Heq0.
          nia.
        }
        pose proof (prime_div_prime _ _ Hx Hpp Hxdiv) as ->.
        assert (Hxge : 2 <= x) by (apply prime_ge_2; exact Hx).
        assert (Hpa_ge : 2 <= a0) by (apply prime_ge_2; exact Hpa).
        assert (1 <= list_prod xs) by (apply Hprod_ge_1; exact Hxs).
        simpl in Heq0.
        nia.
    }
    assert (Hlen2 :
      forall l0 a0 p q,
        Forall prime l0 ->
        prime a0 ->
        list_prod l0 * a0 = p * q ->
        prime p ->
        prime q ->
        length l0 = 1%nat).
    {
      intros l0.
      induction l0 as [|x xs IH]; intros a0 pp qq Hfor Hpa Heq0 Hpp Hpq.
      - exfalso.
        assert (Hadiv : (a0 | pp * qq)%Z) by (exists 1; nia).
        pose proof (prime_mult _ Hpa pp qq Hadiv) as [Hdivp | Hdivq].
        + pose proof (prime_div_prime _ _ Hpa Hpp Hdivp) as ->.
          assert (2 <= qq) by (apply prime_ge_2; exact Hpq).
          nia.
        + pose proof (prime_div_prime _ _ Hpa Hpq Hdivq) as ->.
          assert (2 <= pp) by (apply prime_ge_2; exact Hpp).
          nia.
      - inversion Hfor as [|x' xs' Hx Hxs]; subst.
        assert (Hxdiv : (x | pp * qq)%Z).
        {
          exists (list_prod xs * a0).
          simpl in Heq0.
          nia.
        }
        pose proof (prime_mult _ Hx pp qq Hxdiv) as [Hdivp | Hdivq].
        + pose proof (prime_div_prime _ _ Hx Hpp Hdivp) as ->.
          simpl in Heq0.
          specialize (Hlen1 xs a0 qq Hxs Hpa).
          assert (Heq1 : list_prod xs * a0 = qq) by nia.
          specialize (Hlen1 Heq1 Hpq).
          simpl.
          now rewrite Hlen1.
        + pose proof (prime_div_prime _ _ Hx Hpq Hdivq) as ->.
          simpl in Heq0.
          specialize (Hlen1 xs a0 pp Hxs Hpa).
          assert (Heq1 : list_prod xs * a0 = pp) by nia.
          specialize (Hlen1 Heq1 Hpp).
          simpl.
          now rewrite Hlen1.
    }
    assert (Hlen3 :
      forall l0 a0 p q r,
        Forall prime l0 ->
        prime a0 ->
        list_prod l0 * a0 = p * q * r ->
        prime p ->
        prime q ->
        prime r ->
        length l0 = 2%nat).
    {
      intros l0.
      induction l0 as [|x xs IH]; intros a0 pp qq rr Hfor Hpa Heq0 Hpp Hpq Hpr.
      - exfalso.
        assert (Hadiv : (a0 | pp * (qq * rr))%Z) by (exists 1; nia).
        pose proof (prime_mult _ Hpa pp (qq * rr) Hadiv) as [Hdivp | Hdivqr].
        + pose proof (prime_div_prime _ _ Hpa Hpp Hdivp) as ->.
          assert (2 <= qq) by (apply prime_ge_2; exact Hpq).
          assert (2 <= rr) by (apply prime_ge_2; exact Hpr).
          nia.
        + pose proof (prime_mult _ Hpa qq rr Hdivqr) as [Hdivq | Hdivr].
          * pose proof (prime_div_prime _ _ Hpa Hpq Hdivq) as ->.
            assert (2 <= pp) by (apply prime_ge_2; exact Hpp).
            assert (2 <= rr) by (apply prime_ge_2; exact Hpr).
            nia.
          * pose proof (prime_div_prime _ _ Hpa Hpr Hdivr) as ->.
            assert (2 <= pp) by (apply prime_ge_2; exact Hpp).
            assert (2 <= qq) by (apply prime_ge_2; exact Hpq).
            nia.
      - inversion Hfor as [|x' xs' Hx Hxs]; subst.
        assert (Hxdiv : (x | pp * (qq * rr))%Z).
        {
          exists (list_prod xs * a0).
          simpl in Heq0.
          nia.
        }
        pose proof (prime_mult _ Hx pp (qq * rr) Hxdiv) as [Hdivp | Hdivqr].
        + pose proof (prime_div_prime _ _ Hx Hpp Hdivp) as ->.
          assert (length xs = 1%nat).
          {
            apply Hlen2 with (a0 := a0) (p := qq) (q := rr); auto.
            simpl in Heq0.
            nia.
          }
          simpl.
          now rewrite H.
        + pose proof (prime_mult _ Hx qq rr Hdivqr) as [Hdivq | Hdivr].
          * pose proof (prime_div_prime _ _ Hx Hpq Hdivq) as ->.
            assert (length xs = 1%nat).
            {
              apply Hlen2 with (a0 := a0) (p := pp) (q := rr); auto.
              simpl in Heq0.
              nia.
            }
            simpl.
            now rewrite H.
          * pose proof (prime_div_prime _ _ Hx Hpr Hdivr) as ->.
            assert (length xs = 1%nat).
            {
              apply Hlen2 with (a0 := a0) (p := pp) (q := qq); auto.
              simpl in Heq0.
              nia.
            }
            simpl.
            now rewrite H.
    }
    assert (length l = 2%nat).
    {
      apply Hlen3 with (a0 := a) (p := p1) (q := p2) (r := p3); auto.
      nia.
    }
    lia.
  - intros Hfalse.
    exact Hfalse.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_1 : is_multiply_prime_return_wit_1.
Proof.
  left.
  pre_process.
  assert (Hspec : problem_75_spec_z a_pre 0).
  {
    exact (proof_of_is_multiply_prime_return_wit_1_split_goal_1
      a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
      PreH9 PreH10 PreH11 PreH12).
  }
  entailer!.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_2_split_goal_1 : is_multiply_prime_return_wit_2_split_goal_1.
Proof.
  intros a_pre num a i Hnum Hsquare Hi_lo Hi_hi Ha_lo Ha_hi Hnum_lo Hsum Hinv Hpre Hpre2 Hpre100.
  unfold problem_75_spec_z.
  split.
  - intros _.
    unfold mp_outer_inv in Hinv.
    destruct Hinv as [_ [l [Hlprime [Hllen [Hprod Hnofac]]]]].
    assert (Hprime_a : prime a).
    {
      apply prime_alt.
      split; [lia |].
      intros d Hd Hdiv.
      destruct (Z_lt_ge_dec d i) as [Hdlt | Hdge].
      - specialize (Hnofac d ltac:(lia)).
        destruct Hnofac as [Hrem | Hage].
        + apply Z.rem_divide in Hdiv; [lia | lia].
        + lia.
      - destruct Hdiv as [q Hq].
        assert (Hqpos : 0 < q).
        {
          destruct (Z_le_gt_dec q 0); nia.
        }
        assert (Hqne1 : q <> 1) by (intro; subst; nia).
        assert (Hqge2 : 2 <= q) by lia.
        assert (Hqlt : q < i).
        {
          assert (a = d * q) by lia.
          nia.
        }
        specialize (Hnofac q ltac:(lia)).
        destruct Hnofac as [Hrem | Hage].
        + assert (Hdivq : (q | a)) by (exists d; nia).
          apply Z.rem_divide in Hdivq; [lia | lia].
        + lia.
    }
    assert (length l = 2%nat).
    {
      rewrite Z2Nat.id in Hllen by lia.
      lia.
    }
    destruct l as [|p l'].
    { simpl in H; lia. }
    destruct l' as [|q l''].
    { simpl in H; lia. }
    destruct l'' as [|r l'''].
    2:{ simpl in H; lia. }
    inversion Hlprime as [|? ? Hp Hrest]; subst.
    inversion Hrest as [|? ? Hq _]; subst.
    exists p, q, a.
    repeat split; auto.
    simpl in Hprod.
    nia.
  - intros _.
    lia.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_2 : is_multiply_prime_return_wit_2.
Proof.
  left.
  pre_process.
  assert (Hspec : problem_75_spec_z a_pre 1).
  {
    exact (proof_of_is_multiply_prime_return_wit_2_split_goal_1
      a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
      PreH9 PreH10 PreH11 PreH12).
  }
  entailer!.
Qed.
