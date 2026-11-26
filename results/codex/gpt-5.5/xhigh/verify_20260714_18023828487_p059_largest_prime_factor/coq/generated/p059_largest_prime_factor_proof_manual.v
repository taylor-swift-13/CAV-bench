Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.ZArith.Zquot.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260714_18023828487_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
From SimpleC.EE.CAV.verify_20260714_18023828487_p059_largest_prime_factor Require Import p059_largest_prime_factor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope sac.

Lemma proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_inv.
  repeat split; try lia.
  - rewrite Z.mod_same; lia.
  - intros q _ _ Hdiv; exact Hdiv.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  - unfold lpf_inv, lpf_while_inv in *.
    destruct PreH6 as [Hn [Hmod [Hsmall [Hsmall_le Hlarge]]]].
    repeat split.
    + assert (i <= n).
      {
        destruct (Z_le_gt_dec i n) as [Hin | Hni]; [lia |].
        rewrite Z.quot_small in PreH1 by lia.
        lia.
      }
      assert (i < n).
      {
        destruct (Z.eq_dec i n) as [-> | Hneq]; [| lia].
        rewrite Z.quot_same in PreH1 by lia.
        lia.
      }
      lia.
    + lia.
    + destruct (Z_le_gt_dec i n) as [Hin | Hni]; [lia |].
      rewrite Z.quot_small in PreH1 by lia.
      lia.
    + exact Hmod.
    + intros p Hp Hp2 Hpi.
      exact (Hsmall p Hp Hp2 Hpi).
    + intros p Hp Hp2 Hpi Hndiv.
      exact (Hsmall_le p Hp Hp2 Hpi Hndiv).
    + intros q Hq Hqi Hqdiv.
      exact (Hlarge q Hq ltac:(lia) Hqdiv).
  - unfold lpf_inv in PreH6.
    destruct PreH6 as [Hn _].
    assert (i <= n).
    {
      destruct (Z_le_gt_dec i n) as [Hin | Hni]; [lia |].
      rewrite Z.quot_small in PreH1 by lia.
      lia.
    }
    assert (i < n).
    {
      destruct (Z.eq_dec i n) as [-> | Hneq]; [| lia].
      rewrite Z.quot_same in PreH1 by lia.
      lia.
    }
    lia.
  - unfold lpf_inv in PreH6.
    destruct PreH6 as [Hn _].
    destruct (Z_le_gt_dec i n) as [Hin | Hni]; [lia |].
    rewrite Z.quot_small in PreH1 by lia.
    lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3 : largest_prime_factor_entail_wit_3.
Proof.
  left.
  pre_process.
  assert (Hprime_divisor : forall k, 1 < k -> exists p, prime p /\ (p | k)).
  {
    intros k Hk.
    assert ((fun x => 1 < x -> exists p, prime p /\ (p | x)) k) as HP.
    {
      apply (Zlt_lower_bound_ind (fun x => 1 < x -> exists p, prime p /\ (p | x)) 0).
      - intros x IH _ Hx.
        destruct (prime_dec x) as [Hp | Hnp].
        + exists x.
          split; [exact Hp | exists 1; lia].
        + destruct (not_prime_divide x Hx Hnp) as [d [[Hdlo Hdlt] Hddiv]].
          destruct (IH d ltac:(lia) ltac:(lia)) as [p [Hp Hpd]].
          exists p.
          split; [exact Hp |].
          destruct Hpd as [a Ha].
          destruct Hddiv as [b Hb].
          exists (a * b).
          nia.
      - lia.
    }
    apply HP; exact Hk.
  }
  entailer!.
  - unfold lpf_while_inv in *.
    destruct PreH8 as [HiMax [Hn [Hin [Hmod [Hsmall [Hsmall_le Hlarge]]]]]].
    assert (Hnquot : n = i * (n ÷ i)).
    {
      pose proof (Z.quot_rem n i ltac:(lia)) as Hqr.
      rewrite PreH2 in Hqr.
      lia.
    }
    assert (Hiq : i <= n ÷ i).
    {
      destruct (Z_le_gt_dec i (n ÷ i)) as [Hle | Hlt]; [exact Hle |].
      assert (1 < n ÷ i).
      {
        pose proof (Z.quot_pos n i ltac:(lia) ltac:(lia)).
        destruct (Z_le_gt_dec (n ÷ i) 1); [nia | lia].
      }
      destruct (Hprime_divisor (n ÷ i) ltac:(lia)) as [p [Hp Hpd]].
      assert (Hp2 : 2 <= p) by (apply prime_ge_2; exact Hp).
      assert (Hpi : p < i).
      {
        destruct Hpd as [a Ha].
        assert (1 <= a).
        {
          destruct (Z_le_gt_dec a 0) as [Ha0 | Ha0]; [nia | lia].
        }
        nia.
      }
      assert (Hpdn : (p | n)).
      {
        destruct Hpd as [a Ha].
        exists (a * i).
        nia.
      }
      pose proof (Hsmall p Hp Hp2 Hpi) as [Hnot | Heq].
      + contradiction.
      + nia.
    }
    repeat split.
    + lia.
    + lia.
    + exact Hiq.
    + apply Z.mod_divide; [lia |].
      apply Z.mod_divide in Hmod; [| lia].
      destruct Hmod as [a Ha].
      exists (i * a).
      nia.
    + intros p Hp Hp2 Hpi.
      left.
      intros Hpdq.
      assert (Hpdn : (p | n)).
      {
        destruct Hpdq as [a Ha].
        exists (a * i).
        nia.
      }
      pose proof (Hsmall p Hp Hp2 Hpi) as [Hnot | Heq].
      * contradiction.
      * nia.
    + intros p Hp Hp2 Hpi Hndiv.
      lia.
    + intros q Hq Hqi Hqdiv.
      pose proof (Hlarge q Hq Hqi Hqdiv) as Hqdn.
      apply (Gauss q i (n ÷ i)).
      * rewrite <- Hnquot.
        exact Hqdn.
      * apply prime_rel_prime; [exact Hq |].
        intros [a Ha].
        assert (2 <= q) by (apply prime_ge_2; exact Hq).
        destruct (Z_le_gt_dec a 0) as [Ha0 | Ha0]; nia.
  - assert (Hnquot : n = i * (n ÷ i)).
    {
      pose proof (Z.quot_rem n i ltac:(lia)) as Hqr.
      rewrite PreH2 in Hqr.
      lia.
    }
    nia.
  - unfold lpf_while_inv in PreH8.
    destruct PreH8 as [_ [Hn [Hin [Hmod [Hsmall _]]]]].
    assert (Hnquot : n = i * (n ÷ i)).
    {
      pose proof (Z.quot_rem n i ltac:(lia)) as Hqr.
      rewrite PreH2 in Hqr.
      lia.
    }
    destruct (Z_le_gt_dec i (n ÷ i)) as [Hle | Hlt]; [exact Hle |].
    assert (1 < n ÷ i).
    {
      pose proof (Z.quot_pos n i ltac:(lia) ltac:(lia)).
      destruct (Z_le_gt_dec (n ÷ i) 1); [nia | lia].
    }
    destruct (Hprime_divisor (n ÷ i) ltac:(lia)) as [p [Hp Hpd]].
    assert (Hp2 : 2 <= p) by (apply prime_ge_2; exact Hp).
    assert (Hpi : p < i).
    {
      destruct Hpd as [a Ha].
      assert (1 <= a).
      {
        destruct (Z_le_gt_dec a 0) as [Ha0 | Ha0]; [nia | lia].
      }
      nia.
    }
    assert (Hpdn : (p | n)).
    {
      destruct Hpd as [a Ha].
      exists (a * i).
      nia.
    }
    pose proof (Hsmall p Hp Hp2 Hpi) as [Hnot | Heq].
    + contradiction.
    + nia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4_1 : largest_prime_factor_entail_wit_4_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_inv, lpf_while_inv in *.
  destruct PreH7 as [HiMax [Hn [Hin [Hmod [Hsmall [Hsmall_le Hlarge]]]]]].
  repeat split.
  - lia.
  - exact Hmod.
  - intros p Hp Hp2 Hplt.
    assert (p < i \/ p = i) as [Hlt | ->] by lia.
    + exact (Hsmall p Hp Hp2 Hlt).
    + left.
      intros Hdiv.
      destruct Hdiv as [c Hc].
      apply PreH1.
      apply Z.rem_divide; [lia | exists c; exact Hc].
  - intros p Hp Hp2 Hplt Hndiv.
    assert (p < i \/ p = i) as [Hlt | ->] by lia.
    + exact (Hsmall_le p Hp Hp2 Hlt Hndiv).
    + lia.
  - intros q Hq Hqge Hqdiv.
    exact (Hlarge q Hq ltac:(lia) Hqdiv).
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4_2 : largest_prime_factor_entail_wit_4_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_inv, lpf_while_inv in *.
  destruct PreH8 as [HiMax [Hn [Hin [Hmod [Hsmall [Hsmall_le Hlarge]]]]]].
  assert (n = i) by lia.
  subst n.
  repeat split.
  - lia.
  - exact Hmod.
  - intros p Hp Hp2 Hplt.
    assert (p < i \/ p = i) as [Hlt | ->] by lia.
    + exact (Hsmall p Hp Hp2 Hlt).
    + right; reflexivity.
  - intros p Hp Hp2 Hplt Hndiv.
    assert (p < i \/ p = i) as [Hlt | ->] by lia.
    + exact (Hsmall_le p Hp Hp2 Hlt Hndiv).
    + lia.
  - intros q Hq Hqge Hqdiv.
    assert (q > i) by lia.
    exact (Hlarge q Hq ltac:(lia) Hqdiv).
Qed.

Lemma proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.
Proof.
  left.
  pre_process.
  assert (Hprime_divisor : forall k, 1 < k -> exists p, prime p /\ (p | k)).
  {
    intros k Hk.
    assert ((fun x => 1 < x -> exists p, prime p /\ (p | x)) k) as HP.
    {
      apply (Zlt_lower_bound_ind (fun x => 1 < x -> exists p, prime p /\ (p | x)) 0).
      - intros x IH _ Hx.
        destruct (prime_dec x) as [Hp | Hnp].
        + exists x.
          split; [exact Hp | exists 1; lia].
        + destruct (not_prime_divide x Hx Hnp) as [d [[Hdlo Hdlt] Hddiv]].
          destruct (IH d ltac:(lia) ltac:(lia)) as [p [Hp Hpd]].
          exists p.
          split; [exact Hp |].
          destruct Hpd as [a Ha].
          destruct Hddiv as [b Hb].
          exists (a * b).
          nia.
      - lia.
    }
    apply HP; exact Hk.
  }
  assert (Hquot_lower : forall a b q, 0 <= a -> 0 < b -> q * b <= a -> q <= a ÷ b).
  {
    intros a b q Ha Hb Hle.
    pose proof (Z.quot_rem a b ltac:(lia)) as Hqr.
    pose proof (Z.rem_bound_pos a b Ha Hb) as Hr.
    nia.
  }
  entailer!.
  unfold problem_59_spec, lpf_inv in *.
  destruct PreH6 as [Hn [Hmod [Hsmall [Hsmall_le Hlarge]]]].
  assert (Hnprime : prime n).
  {
    destruct (prime_dec n) as [Hp | Hnp]; [exact Hp |].
    exfalso.
    destruct (Hprime_divisor n ltac:(lia)) as [p [Hp Hpdn]].
    assert (Hp2 : 2 <= p) by (apply prime_ge_2; exact Hp).
    destruct (Z_lt_ge_dec p i) as [Hpi | Hpi].
    - pose proof (Hsmall p Hp Hp2 Hpi) as [Hnot | Heq].
      + contradiction.
      + subst n. exfalso; apply Hnp; exact Hp.
    - destruct Hpdn as [c Hc].
      assert (Hcgt : 1 < c).
      {
        destruct (Z_le_gt_dec c 1) as [Hc1 | Hc1].
        - assert (c = 1) by nia.
          subst c.
          assert (n = p) by lia.
          subst n.
          replace (1 * p) with p in Hnp by lia.
          exfalso; apply Hnp; exact Hp.
        - lia.
      }
      destruct (Z_le_gt_dec i c) as [Hic | Hci].
      + assert (i <= n ÷ i).
        {
          apply Hquot_lower; try lia.
          nia.
        }
        lia.
      + destruct (Hprime_divisor c Hcgt) as [r [Hrprime Hrdc]].
        assert (Hr2 : 2 <= r) by (apply prime_ge_2; exact Hrprime).
        assert (Hri : r < i).
        {
          destruct Hrdc as [a Ha].
          assert (1 <= a).
          {
            destruct (Z_le_gt_dec a 0) as [Ha0 | Ha0]; [nia | lia].
          }
          nia.
        }
        assert (Hrdn : (r | n)).
        {
          destruct Hrdc as [a Ha].
          exists (a * p).
          nia.
        }
        pose proof (Hsmall r Hrprime Hr2 Hri) as [Hnot | Heq].
        * contradiction.
        * subst n.
          nia.
  }
  split; [exact Hnprime |].
  split.
  - apply Z.mod_divide in Hmod; [exact Hmod | lia].
  - intros q [Hq Hqdiv].
    destruct (Z_lt_ge_dec q i) as [Hqi | Hqi].
    + pose proof (prime_ge_2 q Hq) as Hq2.
      pose proof (Hsmall q Hq Hq2 Hqi) as [Hnot | ->]; [| lia].
      exact (Hsmall_le q Hq Hq2 Hqi Hnot).
    + pose proof (Hlarge q Hq Hqi Hqdiv) as Hqdn.
      pose proof (prime_div_prime q n Hq Hnprime Hqdn).
      lia.
Qed.
