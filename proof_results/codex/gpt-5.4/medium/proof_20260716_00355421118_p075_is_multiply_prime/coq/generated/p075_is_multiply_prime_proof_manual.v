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
From SimpleC.EE.CAV.proof_20260716_00355421118_p075_is_multiply_prime Require Import p075_is_multiply_prime_goal.
From SimpleC.EE.CAV.proof_20260716_00355421118_p075_is_multiply_prime Require Import p075_is_multiply_prime_proof_auto.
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
  exists nil.
  split.
  - constructor.
  - split.
    + simpl. lia.
    + split.
      * destruct a_pre; reflexivity.
      * intros k Hk. lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_1 : is_multiply_prime_entail_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_is_multiply_prime_entail_wit_1_split_goal_1 a_pre PreH1 PreH2 PreH3).
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_1_split_goal_1 : is_multiply_prime_entail_wit_3_1_split_goal_1.
Proof.
  intros a_pre num_2 a_2 i_2 num i a
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19.
  unfold mp_outer_inv in *.
  destruct PreH8 as [Ha [l [Hl [Hlen [Heq Hinv]]]]].
  split; [lia |].
  exists l.
  repeat split; auto.
  intros k Hk.
  destruct (Z_lt_ge_dec k i).
  - apply Hinv. lia.
  - assert (k = i) by lia.
    subst k.
    left; exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_1 : is_multiply_prime_entail_wit_3_1.
Proof.
  right.
  pre_process.
  entailer!.
  exact
    (proof_of_is_multiply_prime_entail_wit_3_1_split_goal_1 a_pre num_2 a_2 i_2 num i a
       PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
       PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19).
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_2_split_goal_1 : is_multiply_prime_entail_wit_3_2_split_goal_1.
Proof.
  intros a_pre num_2 a_2 i_2 num i a
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20.
  unfold mp_outer_inv in *.
  destruct PreH9 as [Ha [l [Hl [Hlen [Heq Hinv]]]]].
  split; [lia |].
  exists l.
  repeat split; auto.
  intros k Hk.
  destruct (Z_lt_ge_dec k i).
  - apply Hinv. lia.
  - assert (k = i) by lia.
    subst k.
    right; exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_2 : is_multiply_prime_entail_wit_3_2.
Proof.
  right.
  pre_process.
  entailer!.
  exact
    (proof_of_is_multiply_prime_entail_wit_3_2_split_goal_1 a_pre num_2 a_2 i_2 num i a
       PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
       PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20).
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_1 : is_multiply_prime_entail_wit_4_split_goal_1.
Proof.
  intros a_pre num a i num_2 i_2 a_2
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20.
  unfold mp_outer_inv in *.
  destruct PreH9 as [Ha2_ge [l [Hl [Hlen [Heq Hinv]]]]].
  assert (PreH2_mod : a_2 mod i_2 = 0).
  { now rewrite <- Z.rem_mod_nonneg by lia. }
  assert (Hdiv : a_2 = i_2 * (a_2 / i_2)).
  { apply Z_div_exact_2; [lia |].
    exact PreH2_mod. }
  split.
  - rewrite zdiv_equiv; [|lia|lia].
    rewrite Hdiv in PreH1.
    assert (Hq_gt_1 : 1 < a_2 / i_2) by nia.
    lia.
  - exists (l ++ i_2 :: nil).
    repeat split.
    + apply Forall_app.
      split; [exact Hl |].
      constructor.
      * apply (proj1 (Znumtheory.prime_alt i_2)).
        split.
        -- lia.
        -- intros n Hn Hdivn.
           assert (Hmod0 : a_2 mod n = 0).
           { apply Z.mod_divide; [lia |].
             destruct Hdivn as [q Hq].
             exists (q * (a_2 / i_2)).
             rewrite Hq.
             rewrite Hdiv.
             nia. }
           destruct (Hinv n) as [Hnz | Hle]; try lia.
           ++ contradiction.
           ++ lia.
      * constructor.
    + rewrite app_length.
      simpl.
      rewrite Nat2Z.inj_add.
      simpl.
      lia.
    + assert (Hprod_app : list_prod (l ++ i_2 :: nil) = list_prod l * i_2).
      { induction l as [|x xs IH]; simpl; [ring | rewrite IH; ring]. }
      rewrite Hprod_app.
      rewrite Hdiv.
      lia.
    + intros k Hk.
      destruct (Z_le_gt_dec (a_2 / i_2) k).
      * right; lia.
      * left.
        intro Hmod.
        assert (Hkdiv_q : k | (a_2 / i_2)).
        { apply Zmod_divides; lia. }
        assert (Hmod0 : a_2 mod k = 0).
        { apply Z.mod_divide; [lia |].
          destruct Hkdiv_q as [q Hq].
          exists (q * i_2).
          rewrite Hdiv in Hq.
          subst.
          ring. }
        destruct (Hinv k) as [Hnz | Hle]; try lia.
        -- contradiction.
        -- lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_2 : is_multiply_prime_entail_wit_4_split_goal_2.
Proof.
  intros a_pre num a i num_2 i_2 a_2
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20.
  rewrite zdiv_equiv; [|lia|lia].
  assert (PreH2_mod : a_2 mod i_2 = 0).
  { now rewrite <- Z.rem_mod_nonneg by lia. }
  assert (Hdiv : a_2 = i_2 * (a_2 / i_2)).
  { apply Z_div_exact_2; [lia |].
    exact PreH2_mod. }
  rewrite Hdiv in PreH8.
  lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_3 : is_multiply_prime_entail_wit_4_split_goal_3.
Proof.
  intros a_pre num a i num_2 i_2 a_2
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20.
  rewrite zdiv_equiv; [|lia|lia].
  assert (PreH2_mod : a_2 mod i_2 = 0).
  { now rewrite <- Z.rem_mod_nonneg by lia. }
  assert (Hdiv : a_2 = i_2 * (a_2 / i_2)).
  { apply Z_div_exact_2; [lia |].
    exact PreH2_mod. }
  rewrite Hdiv in PreH4.
  assert (0 < i_2) by lia.
  nia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_4 : is_multiply_prime_entail_wit_4_split_goal_4.
Proof.
  intros a_pre num a i num_2 i_2 a_2
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20.
  rewrite zdiv_equiv; [|lia|lia].
  assert (PreH2_mod : a_2 mod i_2 = 0).
  { now rewrite <- Z.rem_mod_nonneg by lia. }
  assert (Hdiv : a_2 = i_2 * (a_2 / i_2)).
  { apply Z_div_exact_2; [lia |].
    exact PreH2_mod. }
  rewrite Hdiv in PreH1.
  assert (Hq_gt_1 : 1 < a_2 / i_2) by nia.
  lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4 : is_multiply_prime_entail_wit_4.
Proof.
  right.
  pre_process.
  entailer!.
  repeat split.
  - exact
      (proof_of_is_multiply_prime_entail_wit_4_split_goal_1 a_pre num a i num_2 i_2 a_2
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
         PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20).
  - exact
      (proof_of_is_multiply_prime_entail_wit_4_split_goal_2 a_pre num a i num_2 i_2 a_2
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
         PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20).
  - exact
      (proof_of_is_multiply_prime_entail_wit_4_split_goal_3 a_pre num a i num_2 i_2 a_2
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
         PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20).
  - exact
      (proof_of_is_multiply_prime_entail_wit_4_split_goal_4 a_pre num a i num_2 i_2 a_2
         PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
         PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20).
Qed.

Lemma proof_of_is_multiply_prime_return_wit_1_split_goal_1 : is_multiply_prime_return_wit_1_split_goal_1.
Proof.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
    PreH10 PreH11 PreH12.
  unfold mp_outer_inv in PreH9.
  destruct PreH9 as [Ha_ge [l [Hl [Hlen [Heq Hinv]]]]].
  assert (Hprime_a : prime a).
  {
    apply (proj1 (Znumtheory.prime_alt a)).
    split.
    - lia.
    - intros n Hn Hdivn.
      destruct Hdivn as [q Hq].
      assert (Hq_gt_1 : 1 < q).
      { subst a. nia. }
      assert (Hsmall : n < i \/ q < i) by (subst a; nia).
      destruct Hsmall as [Hn_lt | Hq_lt].
      + assert (Hmod0 : a mod n = 0).
        { apply Z.mod_divide; [lia |].
          exists q.
          lia. }
        destruct (Hinv n) as [Hnz | Hle]; try lia.
        * contradiction.
        * lia.
      + assert (Hmod0 : a mod q = 0).
        { apply Z.mod_divide; [lia |].
          exists n.
          subst a.
          ring. }
        destruct (Hinv q) as [Hnz | Hle]; try lia.
        * contradiction.
        * lia.
  }
  unfold problem_75_spec_z.
  split.
  - intro H.
    contradiction.
  - intros (p1 & p2 & p3 & Hp1 & Hp2 & Hp3 & Hspec).
    assert (Hprod_one :
      forall l q,
        Forall prime l ->
        list_prod l = q ->
        prime q ->
        Z.of_nat (length l) = 1).
    {
      intros l0 q HForall.
      induction HForall as [|x xs Hx Hxs IH]; intros Heq_q Hq.
      - simpl in Heq_q.
        pose proof (Znumtheory.prime_ge_2 _ Hq).
        lia.
      - destruct xs as [|y ys].
        + simpl in Heq_q.
          lia.
        + simpl in Heq_q.
          assert (Hx_div_q : x | q).
          { exists (y * list_prod ys). lia. }
          assert (Hx_eq_q : x = q) by (eapply Znumtheory.prime_div_prime; eauto).
          subst q.
          assert (Htail : y * list_prod ys = 1) by nia.
          inversion Hxs as [|y' ys' Hy Hys]; subst.
          assert (1 <= list_prod ys).
          { clear -Hys.
            induction Hys; simpl; try lia.
            pose proof (Znumtheory.prime_ge_2 _ H).
            nia. }
          pose proof (Znumtheory.prime_ge_2 _ Hy).
          nia.
    }
    assert (Hprod_two :
      forall l q r,
        Forall prime l ->
        list_prod l = q * r ->
        prime q ->
        prime r ->
        Z.of_nat (length l) = 2).
    {
      intros l0 q r HForall.
      induction HForall as [|x xs Hx Hxs IH]; intros Heq_qr Hq Hr.
      - simpl in Heq_qr.
        pose proof (Znumtheory.prime_ge_2 _ Hq).
        pose proof (Znumtheory.prime_ge_2 _ Hr).
        lia.
      - simpl in Heq_qr.
        assert (Hx_div_qr : x | q * r).
        { exists (list_prod xs). exact Heq_qr. }
        destruct (Znumtheory.prime_mult x Hx q r Hx_div_qr) as [Hx_div_q | Hx_div_r].
        + assert (Hx_eq_q : x = q) by (eapply Znumtheory.prime_div_prime; eauto).
          subst q.
          assert (Hrest : list_prod xs = r) by nia.
          specialize (Hprod_one xs r Hxs Hrest Hr).
          simpl.
          lia.
        + assert (Hx_eq_r : x = r) by (eapply Znumtheory.prime_div_prime; eauto).
          subst r.
          assert (Hrest : list_prod xs = q) by nia.
          specialize (Hprod_one xs q Hxs Hrest Hq).
          simpl.
          lia.
    }
    assert (Ha_div : a | p1 * (p2 * p3)).
    { exists (list_prod l). nia. }
    assert (Hnum2 : num = 2).
    {
      destruct (Znumtheory.prime_mult a Hprime_a p1 (p2 * p3) Ha_div) as [Ha_p1 | Ha_p23].
      - assert (Ha_eq_p1 : a = p1) by (eapply Znumtheory.prime_div_prime; eauto).
        subst p1.
        assert (Htwo : Z.of_nat (length l) = 2).
        { eapply Hprod_two; eauto. nia. }
        lia.
      - destruct (Znumtheory.prime_mult a Hprime_a p2 p3 Ha_p23) as [Ha_p2 | Ha_p3].
        + assert (Ha_eq_p2 : a = p2) by (eapply Znumtheory.prime_div_prime; eauto).
          subst p2.
          assert (Htwo : Z.of_nat (length l) = 2).
          { eapply Hprod_two; eauto. nia. }
          lia.
        + assert (Ha_eq_p3 : a = p3) by (eapply Znumtheory.prime_div_prime; eauto).
          subst p3.
          assert (Htwo : Z.of_nat (length l) = 2).
          { eapply Hprod_two; eauto. nia. }
          lia.
    }
    lia.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_1 : is_multiply_prime_return_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  exact
    (proof_of_is_multiply_prime_return_wit_1_split_goal_1 a_pre num a i PreH1 PreH2 PreH3
       PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.

Lemma proof_of_is_multiply_prime_return_wit_2_split_goal_1 : is_multiply_prime_return_wit_2_split_goal_1.
Proof.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
    PreH10 PreH11 PreH12.
  unfold mp_outer_inv in PreH9.
  destruct PreH9 as [Ha_ge [l [Hl [Hlen [Heq Hinv]]]]].
  assert (Hprime_a : prime a).
  {
    apply (proj1 (Znumtheory.prime_alt a)).
    split.
    - lia.
    - intros n Hn Hdivn.
      destruct Hdivn as [q Hq].
      assert (Hq_gt_1 : 1 < q).
      { subst a. nia. }
      assert (Hsmall : n < i \/ q < i) by (subst a; nia).
      destruct Hsmall as [Hn_lt | Hq_lt].
      + assert (Hmod0 : a mod n = 0).
        { apply Z.mod_divide; [lia |].
          exists q.
          lia. }
        destruct (Hinv n) as [Hnz | Hle]; try lia.
        * contradiction.
        * lia.
      + assert (Hmod0 : a mod q = 0).
        { apply Z.mod_divide; [lia |].
          exists n.
          subst a.
          ring. }
        destruct (Hinv q) as [Hnz | Hle]; try lia.
        * contradiction.
        * lia.
  }
  unfold problem_75_spec_z.
  split.
  - intro _.
    rewrite PreH1 in Hlen.
    destruct l as [|p1 [|p2 tl]]; simpl in Hlen; try lia.
    destruct tl as [|p3 tl']; simpl in Hlen; try lia.
    inversion Hl as [|? ? Hp1 Hl1]; subst.
    inversion Hl1 as [|? ? Hp2 Hl2]; subst.
    exists p1, p2, a.
    repeat split; auto.
    simpl in Heq.
    nia.
  - intros _.
    discriminate.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_2 : is_multiply_prime_return_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  exact
    (proof_of_is_multiply_prime_return_wit_2_split_goal_1 a_pre num a i PreH1 PreH2 PreH3
       PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.
