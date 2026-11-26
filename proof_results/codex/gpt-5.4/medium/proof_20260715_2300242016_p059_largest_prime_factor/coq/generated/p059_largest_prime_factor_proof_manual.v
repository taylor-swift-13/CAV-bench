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
From SimpleC.EE.CAV.proof_20260715_2300242016_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
From SimpleC.EE.CAV.proof_20260715_2300242016_p059_largest_prime_factor Require Import p059_largest_prime_factor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

Lemma proof_of_largest_prime_factor_safety_wit_5_split_goal_1 : largest_prime_factor_safety_wit_5_split_goal_1.
Proof.
  unfold largest_prime_factor_safety_wit_5_split_goal_1.
  intros.
  entailer!.
  unfold lpf_while_inv in PreH3.
  lia.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_5_split_goal_2 : largest_prime_factor_safety_wit_5_split_goal_2.
Proof.
  unfold largest_prime_factor_safety_wit_5_split_goal_2.
  intros.
  entailer!.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_5 : largest_prime_factor_safety_wit_5.
Proof.
  unfold largest_prime_factor_safety_wit_5.
  right.
  intros.
  entailer!.
  unfold lpf_while_inv in PreH3.
  lia.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_6_split_goal_1 : largest_prime_factor_safety_wit_6_split_goal_1.
Proof.
  unfold largest_prime_factor_safety_wit_6_split_goal_1.
  intros.
  entailer!.
  unfold lpf_while_inv in PreH4.
  lia.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_6_split_goal_2 : largest_prime_factor_safety_wit_6_split_goal_2.
Proof.
  unfold largest_prime_factor_safety_wit_6_split_goal_2.
  intros.
  entailer!.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_6 : largest_prime_factor_safety_wit_6.
Proof.
  unfold largest_prime_factor_safety_wit_6.
  right.
  intros.
  entailer!.
  unfold lpf_while_inv in PreH4.
  lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_1_split_goal_1 : largest_prime_factor_entail_wit_1_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_1_split_goal_1.
  intros.
  unfold lpf_inv.
  split; [lia |].
  split.
  - rewrite Z.mod_same; lia.
  - split.
    + intros p Hp Hp_ge_2 Hp_lt_2. left. intro Hdiv. lia.
    + split.
      * intros p Hp Hp_ge_2 Hp_lt_2 Hndiv. lia.
      * intros. auto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Proof.
  unfold largest_prime_factor_entail_wit_1.
  right.
  intros.
  entailer!.
  apply proof_of_largest_prime_factor_entail_wit_1_split_goal_1; auto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2_split_goal_1 : largest_prime_factor_entail_wit_2_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_2_split_goal_1.
  intros.
  unfold lpf_while_inv, lpf_inv in *.
  destruct PreH3 as (Hn_ge_2 & Hmod & Hsmall & Hsmall_le & Hbig).
  assert (Hquot_div : n ÷ i = n / i) by (apply Z.quot_div_nonneg; lia).
  rewrite Hquot_div in PreH1.
  repeat split; try assumption.
  - assert (Hdiv_le_n : n / i <= n) by (apply Z.div_le_upper_bound; nia).
    assert (Hdiv_lt_n : n / i < n) by (apply Z.div_lt; lia).
    assert (Hi_le_n : i <= n).
    {
      apply Z.le_trans with (m := n / i).
      - exact PreH1.
      - exact Hdiv_le_n.
    }
    assert (Hi_lt_n : i < n) by lia.
    assert (n <= n_pre) by (apply Z.divide_pos_le; [lia | apply Z.mod_divide; lia]).
    apply Z.le_trans with (m := n).
    + lia.
    + apply Z.le_trans with (m := n_pre); lia.
  - assert (Hdiv_le_n : n / i <= n) by (apply Z.div_le_upper_bound; nia).
    apply Z.le_trans with (m := n / i).
    + exact PreH1.
    + exact Hdiv_le_n.
  - intros; apply Hbig; auto; lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Proof.
  unfold largest_prime_factor_entail_wit_2.
  right.
  intros.
  entailer!.
  apply proof_of_largest_prime_factor_entail_wit_2_split_goal_1; auto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_1_split_goal_1 : largest_prime_factor_entail_wit_3_1_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_3_1_split_goal_1.
  intros.
  unfold lpf_inv, lpf_while_inv in *.
  destruct PreH3 as (Himax & Hn_ge_2 & Hi_le_n & Hmod & Hsmall & Hsmall_le & Hbig).
  repeat split; try assumption.
  - intros p Hp Hp_ge_2 Hp_lt.
    assert (Hp_lt_or_eq : p < i \/ p = i) by lia.
    destruct Hp_lt_or_eq as [Hp_lt_i | ->].
    + apply Hsmall; auto.
    + left.
      intro Hdiv.
      apply PreH1.
      apply Z.rem_divide in Hdiv; [exact Hdiv | lia].
  - intros p Hp Hp_ge_2 Hp_lt Hndiv.
    assert (Hp_lt_or_eq : p < i \/ p = i) by lia.
    destruct Hp_lt_or_eq as [Hp_lt_i | ->].
    + apply Hsmall_le; auto.
    + exact Hi_le_n.
  - intros q Hq Hq_ge Hq_div.
    apply Hbig; auto; lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_1 : largest_prime_factor_entail_wit_3_1.
Proof.
  unfold largest_prime_factor_entail_wit_3_1.
  right.
  intros.
  entailer!.
  exact
    (proof_of_largest_prime_factor_entail_wit_3_1_split_goal_1
       n_pre n_2 i_2 n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_2_split_goal_1 : largest_prime_factor_entail_wit_3_2_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_3_2_split_goal_1.
  intros.
  unfold lpf_inv, lpf_while_inv in *.
  destruct PreH4 as (Himax & Hn_ge_2 & Hi_le_n & Hmod & Hsmall & Hsmall_le & Hbig).
  assert (Hn_eq_i : n = i) by
    (destruct (Z_lt_ge_dec n i) as [Hlt | Hge];
      [rewrite Z.rem_small in PreH2 by lia; lia | lia]).
  repeat split; try assumption.
  - intros p Hp Hp_ge_2 Hp_lt.
    assert (Hp_lt_or_eq : p < i \/ p = i) by lia.
    destruct Hp_lt_or_eq as [Hp_lt_i | Hp_eq_i].
    + apply Hsmall; auto.
    + right. subst p. exact Hn_eq_i.
  - intros p Hp Hp_ge_2 Hp_lt Hndiv.
    assert (Hp_lt_or_eq : p < i \/ p = i) by lia.
    destruct Hp_lt_or_eq as [Hp_lt_i | Hp_eq_i].
    + apply Hsmall_le; auto.
    + subst p. lia.
  - intros q Hq Hq_ge Hq_div.
    apply Hbig; auto; lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_2 : largest_prime_factor_entail_wit_3_2.
Proof.
  unfold largest_prime_factor_entail_wit_3_2.
  right.
  intros.
  entailer!.
  exact
    (proof_of_largest_prime_factor_entail_wit_3_2_split_goal_1
       n_pre n_2 i_2 n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4_split_goal_1 : largest_prime_factor_entail_wit_4_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_4_split_goal_1.
  intros.
  unfold lpf_while_inv in *.
  destruct PreH4 as (Himax & Hn_ge_2 & Hi_le_n & Hmod & Hsmall & Hsmall_le & Hbig).
  remember (n_2 ÷ i_2) as q eqn:Hq.
  assert (Hn2_eq : n_2 = i_2 * q).
  {
    assert (Hqr : n_2 = i_2 * (n_2 ÷ i_2) + Z.rem n_2 i_2) by (apply Z.quot_rem; lia).
    rewrite PreH2 in Hqr.
    rewrite Z.add_0_r in Hqr.
    rewrite <- Hq in Hqr.
    exact Hqr.
  }
  assert (Hq_div_n2 : (q | n_2)).
  {
    exists i_2.
    exact Hn2_eq.
  }
  assert (Hq_nonneg : 0 <= q) by (rewrite Hq; apply Z.quot_pos; lia).
  assert (Hq_ge_2 : 2 <= q).
  {
    destruct (Z_lt_ge_dec q 2) as [Hlt | Hge]; [| lia].
    assert (q = 0 \/ q = 1) by lia.
    destruct H as [Hq0 | Hq1]; subst q; lia.
  }
  assert (Hprime_divisor : forall m : Z, 1 < m -> exists p : Z, Znumtheory.prime p /\ (p | m)).
  {
    intros m Hm.
    pattern m.
    apply
      (well_founded_induction
         (Z.lt_wf 0)
         (fun x => 1 < x -> exists p : Z, Znumtheory.prime p /\ (p | x))).
    intros x IH Hx.
    destruct (Znumtheory.prime_dec x) as [Hx_prime | Hx_not_prime].
    {
      exists x.
      split.
      - exact Hx_prime.
      - exists 1. ring.
    }
    {
      destruct (Znumtheory.not_prime_divide x Hx Hx_not_prime) as [d [[Hd_gt_1 Hd_lt_x] Hd_div_x]].
      assert (0 <= d < x) by lia.
      specialize (IH d H Hd_gt_1).
      destruct IH as [p [Hp Hpdiv]].
      exists p. split; auto.
      eapply Z.divide_trans; eauto.
    }
  }
  assert (Hq_ge_i : i_2 <= q).
  {
    destruct (Z_lt_ge_dec q i_2) as [Hq_lt_i | Hq_ge_i]; [| exact Hq_ge_i].
    destruct (Hprime_divisor q) as [p [Hp Hpdiv_q]]; try lia.
    assert (Hp_ge_2 : 2 <= p) by (apply prime_ge_2; exact Hp).
    assert (Hp_le_q : p <= q) by (apply Z.divide_pos_le; [lia | exact Hpdiv_q]).
    assert (Hp_lt_i : p < i_2) by lia.
    assert (Hpdiv_n2 : (p | n_2)) by (eapply Z.divide_trans; eauto).
    destruct (Hsmall p Hp Hp_ge_2 Hp_lt_i) as [Hp_not_div_n2 | Hn2_eq_p].
    - contradiction.
    - lia.
  }
  repeat split.
  - exact Himax.
  - exact Hq_ge_2.
  - exact Hq_ge_i.
  - apply Z.mod_divide; [lia |].
    apply Z.mod_divide in Hmod; [| lia].
    eapply Z.divide_trans; eauto.
  - intros p Hp Hp_ge_2 Hp_lt_i.
    left.
    intro Hpdiv_q.
    assert (Hpdiv_n2 : p | n_2) by (eapply Z.divide_trans; eauto).
    destruct (Hsmall p Hp Hp_ge_2 Hp_lt_i) as [Hp_not_div_n2 | Hn2_eq_p].
    + contradiction.
    + lia.
  - intros p Hp Hp_ge_2 Hp_lt_i Hp_not_div_q.
    lia.
  - intros r Hr Hr_gt_i Hdiv_npre.
    assert (Hr_div_n2 : (r | n_2)) by (apply Hbig; auto).
    assert (Hr_not_div_i : ~ (r | i_2)).
    {
      intro Hr_div_i.
      assert (r <= i_2) by (apply Z.divide_pos_le; [apply prime_ge_2; exact Hr | exact Hr_div_i]).
      lia.
    }
    assert (Hrel : rel_prime r i_2) by (apply prime_rel_prime; auto).
    rewrite Hn2_eq in Hr_div_n2.
    apply (Gauss r i_2 q); auto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4 : largest_prime_factor_entail_wit_4.
Proof.
  unfold largest_prime_factor_entail_wit_4.
  right.
  intros.
  entailer!.
  exact
    (proof_of_largest_prime_factor_entail_wit_4_split_goal_1
       n_pre n i n_2 i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
Qed.

Lemma proof_of_largest_prime_factor_return_wit_1_split_goal_1 : largest_prime_factor_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.
Proof. Admitted. 
