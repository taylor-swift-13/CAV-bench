Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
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
From SimpleC.EE.CAV.verify_20260718_0211591412_p075_is_multiply_prime Require Import p075_is_multiply_prime_goal.
From SimpleC.EE.CAV.verify_20260718_0211591412_p075_is_multiply_prime Require Import p075_is_multiply_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p075_is_multiply_prime.
Local Open Scope sac.

Lemma proof_of_is_multiply_prime_safety_wit_7_split_goal_1 : is_multiply_prime_safety_wit_7_split_goal_1.
Proof.
  pre_process.
  entailer!.
  destruct PreH10 as [_ [l [Hprimes [Hlen [Heq _]]]]].
  assert (Hprod_ge_len : Z.of_nat (length l) + 1 <= list_prod l).
  {
    clear -Hprimes.
    induction Hprimes; simpl.
    - lia.
    - apply prime_alt in H.
      destruct H as [Hx2 _].
      nia.
  }
  rewrite Hlen in Hprod_ge_len.
  assert (num + 1 <= a_pre).
  {
    rewrite Heq.
    nia.
  }
  nia.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_7_split_goal_2 : is_multiply_prime_safety_wit_7_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_7 : is_multiply_prime_safety_wit_7.
Proof.
  left.
  pre_process.
  entailer!.
  destruct PreH10 as [_ [l [Hprimes [Hlen [Heq _]]]]].
  assert (Hprod_ge_len : Z.of_nat (length l) + 1 <= list_prod l).
  {
    clear -Hprimes.
    induction Hprimes; simpl.
    - lia.
    - apply prime_alt in H.
      destruct H as [Hx2 _].
      nia.
  }
  rewrite Hlen in Hprod_ge_len.
  assert (num + 1 <= a_pre).
  {
    rewrite Heq.
    nia.
  }
  nia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_1_split_goal_1 : is_multiply_prime_entail_wit_1_split_goal_1.
Proof.
  intros a_pre PreH1 PreH2 PreH3.
  unfold mp_outer_inv.
  split; [lia |].
  exists nil.
  split.
  - constructor.
  - split.
    + reflexivity.
    + split.
      * simpl.
        destruct a_pre; reflexivity.
      * intros k Hk.
        lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_1 : is_multiply_prime_entail_wit_1.
Proof.
  right.
  intros a_pre PreH1 PreH2 PreH3.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_is_multiply_prime_entail_wit_1_split_goal_1; auto.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_1_split_goal_1 : is_multiply_prime_entail_wit_3_1_split_goal_1.
Proof.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  destruct PreH9 as [Ha [l [Hprimes [Hlen [Heq Hsmall]]]]].
  split; [exact Ha |].
  exists l.
  repeat split; try exact Hprimes; try exact Hlen; try exact Heq.
  intros k Hk.
  assert (k < i \/ k = i) by lia.
  destruct H as [Hlt | ->].
  - apply Hsmall.
    lia.
  - left.
    exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_1 : is_multiply_prime_entail_wit_3_1.
Proof.
  right.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_is_multiply_prime_entail_wit_3_1_split_goal_1; auto.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_2_split_goal_1 : is_multiply_prime_entail_wit_3_2_split_goal_1.
Proof.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  destruct PreH10 as [Ha [l [Hprimes [Hlen [Heq Hsmall]]]]].
  split; [exact Ha |].
  exists l.
  repeat split; try exact Hprimes; try exact Hlen; try exact Heq.
  intros k Hk.
  assert (k < i \/ k = i) by lia.
  destruct H as [Hlt | ->].
  - apply Hsmall.
    lia.
  - right.
    exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_2 : is_multiply_prime_entail_wit_3_2.
Proof.
  right.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_is_multiply_prime_entail_wit_3_2_split_goal_1; auto.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_1 : is_multiply_prime_entail_wit_4_split_goal_1.
Proof.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  destruct PreH10 as [Ha [l [Hprimes [Hlen [Heq Hsmall]]]]].
  apply Z.rem_divide in PreH2; [| lia].
  destruct PreH2 as [q Hq].
  assert (Hqeq : (a ÷ i) = q).
  {
    rewrite Hq.
    rewrite Z.quot_mul; lia.
  }
  assert (Hprime_i : prime i).
  {
	    apply prime_alt.
	    split; [lia |].
	    intros n Hn Hdivn.
	    assert (Hrange : 2 <= n < i) by lia.
	    specialize (Hsmall n Hrange).
	    destruct Hsmall as [Hrem | Hle].
	    - apply Hrem.
	      apply Z.rem_divide; [lia |].
	      destruct Hdivn as [r Hr].
	      exists (r * q).
	      nia.
    - lia.
  }
  assert (1 < q).
  {
    rewrite Hq in PreH1.
    nia.
  }
  split.
  - rewrite Hqeq.
    lia.
  - exists (l ++ i :: nil).
    split.
    + apply Forall_app.
      split.
      * exact Hprimes.
      * constructor; [exact Hprime_i | constructor].
    + split.
      * rewrite app_length.
        simpl.
        rewrite Nat2Z.inj_add.
        simpl.
        rewrite Hlen.
        lia.
      * split.
        -- assert (Hprod_app : list_prod (l ++ i :: nil) = list_prod l * i).
           {
             induction l as [|x xs IH]; simpl; nia.
           }
           rewrite Hprod_app.
           rewrite Heq.
           rewrite Hq.
           rewrite Hqeq.
           nia.
        -- intros k Hk.
           destruct (Hsmall k Hk) as [Hrem | Hle].
           ++ left.
              intro Hnewrem.
              apply Hrem.
              apply Z.rem_divide; [lia |].
              apply Z.rem_divide in Hnewrem; [| lia].
              destruct Hnewrem as [r Hr].
              exists (i * r).
              rewrite Hq.
              rewrite Hqeq in Hr.
              nia.
           ++ lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_2 : is_multiply_prime_entail_wit_4_split_goal_2.
Proof.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  apply Z.quot_le_upper_bound.
  lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_3 : is_multiply_prime_entail_wit_4_split_goal_3.
Proof.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  apply Z.rem_divide in PreH2; [| lia].
  destruct PreH2 as [q Hq].
  assert (Hqeq : (a ÷ i) = q).
  {
    rewrite Hq.
    rewrite Z.quot_mul; lia.
  }
  assert (1 < q).
  {
    rewrite Hq in PreH1.
    nia.
  }
  rewrite Hqeq.
  lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4 : is_multiply_prime_entail_wit_4.
Proof.
  right.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    repeat split.
    + apply proof_of_is_multiply_prime_entail_wit_4_split_goal_1; auto.
    + apply proof_of_is_multiply_prime_entail_wit_4_split_goal_2; auto.
    + apply proof_of_is_multiply_prime_entail_wit_4_split_goal_3; auto.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_1_split_goal_1 : is_multiply_prime_return_wit_1_split_goal_1.
Proof.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  destruct PreH10 as [Ha [l [Hprimes [Hlen [Heq Hsmall]]]]].
  assert (Hprime_a : prime a).
  {
    apply prime_alt.
    split; [lia |].
    intros n Hn Hdivn.
    destruct (Z_lt_ge_dec n i) as [Hlt | Hge].
    - destruct (Hsmall n) as [Hrem | Hle]; try lia.
      + apply Hrem.
        apply Z.rem_divide; lia.
      + lia.
    - destruct Hdivn as [q Hq].
      assert (0 < q).
      {
        destruct (Z_le_gt_dec q 0) as [Hqle | Hqgt]; [| lia].
        assert (q * n <= 0) by nia.
        nia.
      }
      assert (q <> 1).
      {
        intros ->.
        lia.
      }
      assert (2 <= q) by lia.
      assert (q < i).
      {
        destruct (Z_lt_ge_dec q i) as [Hqi | Hqge]; [lia |].
        rewrite Hq in PreH2.
        nia.
      }
      destruct (Hsmall q) as [Hrem | Hle]; try lia.
      + apply Hrem.
        apply Z.rem_divide; [lia |].
        exists n.
        nia.
      + rewrite Hq in Hle.
        nia.
  }
  assert (Hdiv_prime_eq :
    forall p q, prime p -> prime q -> Z.divide p q -> p = q).
  {
    intros p q Hp Hq [m Hm].
    assert (0 < m).
    {
      apply prime_alt in Hq.
      destruct Hq as [Hq2 _].
      nia.
    }
    destruct (Z_lt_ge_dec p q) as [Hlt | Hge].
    - apply prime_alt in Hq.
      destruct Hq as [_ Hq].
      exfalso.
      apply (Hq p); try lia.
      exists m.
      exact Hm.
    - nia.
  }
  assert (Hlen1 :
    forall l0 p,
      Forall prime l0 ->
      prime p ->
      list_prod l0 = p ->
      Z.of_nat (length l0) = 1).
  {
    intros l0 p Hfor0 Hp0 Heq0.
    destruct l0 as [|x xs].
    - simpl in Heq0.
      apply prime_alt in Hp0.
      destruct Hp0 as [Hp2 _].
      nia.
    - simpl in Heq0.
      inversion Hfor0 as [|x' xs' Hx Hxs]; subst.
      assert (x = p).
      {
        apply Hdiv_prime_eq; try assumption.
        exists (list_prod xs).
        nia.
      }
      subst x.
      assert (Hxs_prod : list_prod xs = 1) by nia.
      destruct xs as [|y ys].
      + simpl.
        lia.
      + simpl in Hxs_prod.
        inversion Hxs as [|y' ys' Hy Hys]; subst.
        apply prime_alt in Hy.
        destruct Hy as [Hy2 _].
        nia.
  }
  assert (Hlen2 :
    forall l0 p q,
      Forall prime l0 ->
      prime p ->
      prime q ->
      list_prod l0 = p * q ->
      Z.of_nat (length l0) = 2).
  {
    intros l0 p q Hfor0 Hp0 Hq0 Heq0.
    destruct l0 as [|x xs].
    - simpl in Heq0.
      apply prime_alt in Hp0.
      destruct Hp0 as [Hp2 _].
      apply prime_alt in Hq0.
      destruct Hq0 as [Hq2 _].
      nia.
    - simpl in Heq0.
      inversion Hfor0 as [|x' xs' Hx Hxs]; subst.
      assert (Hdivx : Z.divide x (p * q)).
      {
        exists (list_prod xs).
        nia.
      }
      destruct (prime_mult x p q Hx Hdivx) as [Hdivp | Hdivq].
      + assert (x = p) by (apply Hdiv_prime_eq; try assumption).
        subst x.
        assert (Hxs_prod : list_prod xs = q) by nia.
        pose proof (Hlen1 xs q Hxs Hq0 Hxs_prod) as Hlen_xs.
        simpl.
        nia.
      + assert (x = q) by (apply Hdiv_prime_eq; try assumption).
        subst x.
        assert (Hxs_prod : list_prod xs = p) by nia.
        pose proof (Hlen1 xs p Hxs Hp0 Hxs_prod) as Hlen_xs.
        simpl.
        nia.
  }
  split.
  - intros Hfalse.
    contradiction.
  - intros (p1 & p2 & p3 & Hp1 & Hp2 & Hp3 & Hprod3).
    assert (Hdiva : Z.divide a (p1 * p2 * p3)).
    {
      exists (list_prod l).
      rewrite Heq in Hprod3.
      nia.
    }
    destruct (prime_mult a p1 (p2 * p3) Hprime_a Hdiva) as [Hdivp1 | Hdiv23].
    + assert (a = p1) by (apply Hdiv_prime_eq; try assumption).
      pose proof (Hlen2 l p2 p3 Hprimes Hp2 Hp3 _) as Htwo.
      * rewrite Hlen in Htwo.
        lia.
      * rewrite Heq in Hprod3.
        subst p1.
        nia.
    + destruct (prime_mult a p2 p3 Hprime_a Hdiv23) as [Hdivp2 | Hdivp3].
      * assert (a = p2) by (apply Hdiv_prime_eq; try assumption).
        pose proof (Hlen2 l p1 p3 Hprimes Hp1 Hp3 _) as Htwo.
        -- rewrite Hlen in Htwo.
           lia.
        -- rewrite Heq in Hprod3.
           subst p2.
           nia.
      * assert (a = p3) by (apply Hdiv_prime_eq; try assumption).
        pose proof (Hlen2 l p1 p2 Hprimes Hp1 Hp2 _) as Htwo.
        -- rewrite Hlen in Htwo.
           lia.
        -- rewrite Heq in Hprod3.
           subst p3.
           nia.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_1 : is_multiply_prime_return_wit_1.
Proof.
  left.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_is_multiply_prime_return_wit_1_split_goal_1; auto.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_2_split_goal_1 : is_multiply_prime_return_wit_2_split_goal_1.
Proof.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  destruct PreH10 as [Ha [l [Hprimes [Hlen [Heq Hsmall]]]]].
  assert (Hprime_a : prime a).
  {
    apply prime_alt.
    split; [lia |].
    intros n Hn Hdivn.
    destruct (Z_lt_ge_dec n i) as [Hlt | Hge].
    - destruct (Hsmall n) as [Hrem | Hle]; try lia.
      + apply Hrem.
        apply Z.rem_divide; lia.
      + lia.
    - destruct Hdivn as [q Hq].
      assert (0 < q).
      {
        destruct (Z_le_gt_dec q 0) as [Hqle | Hqgt]; [| lia].
        assert (q * n <= 0) by nia.
        nia.
      }
      assert (q <> 1).
      {
        intros ->.
        lia.
      }
      assert (2 <= q) by lia.
      assert (q < i).
      {
        destruct (Z_lt_ge_dec q i) as [Hqi | Hqge]; [lia |].
        rewrite Hq in PreH2.
        nia.
      }
      destruct (Hsmall q) as [Hrem | Hle]; try lia.
      + apply Hrem.
        apply Z.rem_divide; [lia |].
        exists n.
        nia.
      + rewrite Hq in Hle.
        nia.
  }
  split.
  - intros _.
    destruct l as [|p l1].
    { simpl in Hlen. lia. }
    destruct l1 as [|q l2].
    { simpl in Hlen. lia. }
    destruct l2 as [|r l3].
    2:{ simpl in Hlen. lia. }
    inversion Hprimes as [|p' l' Hp Htail]; subst.
    inversion Htail as [|q' l'' Hq Htail2]; subst.
    inversion Htail2; subst.
    exists p, q, a.
    repeat split; try assumption.
    simpl in Heq.
    nia.
  - intros _.
    discriminate.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_2 : is_multiply_prime_return_wit_2.
Proof.
  left.
  intros a_pre num a i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_is_multiply_prime_return_wit_2_split_goal_1; auto.
Qed.
