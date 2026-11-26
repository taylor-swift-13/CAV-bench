Require Import Coq.ZArith.ZArith.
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
From SimpleC.EE.CAV.verify_20260714_21160327596_p075_is_multiply_prime Require Import p075_is_multiply_prime_goal.
From SimpleC.EE.CAV.verify_20260714_21160327596_p075_is_multiply_prime Require Import p075_is_multiply_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p075_is_multiply_prime.
Local Open Scope sac.

Lemma proof_of_is_multiply_prime_entail_wit_1 : is_multiply_prime_entail_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold mp_outer_inv.
  split; [lia |].
  exists nil.
  split.
  - constructor.
  - split.
    + reflexivity.
    + split.
      * destruct a_pre; simpl; lia.
      * intros k Hk. lia.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_3 : is_multiply_prime_safety_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_7 : is_multiply_prime_safety_wit_7.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_9 : is_multiply_prime_safety_wit_9.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_10 : is_multiply_prime_safety_wit_10.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3 : is_multiply_prime_entail_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  unfold mp_outer_inv in PreH10 |- *.
  destruct PreH10 as [Ha [l [Hlprime [Hlen [Hprod Hnodiv]]]]].
  change (Z.rem a i = 0) in PreH2.
  assert (Hdiv : (i | a)).
  {
    apply Z.rem_divide.
    - lia.
    - exact PreH2.
  }
  assert (Hquot : a = i * (a / i)).
  {
    apply Z.div_exact.
    - lia.
    - exact Hdiv.
  }
  assert (Hquot_eq : a ÷ i = a / i).
  {
    apply Z.quot_div_exact.
    - lia.
    - exact Hdiv.
  }
  split.
  - rewrite Hquot_eq.
    assert (1 < a / i).
    { rewrite <- Hquot. nia. }
    lia.
  - exists (i :: l).
    repeat split.
    + assert (Hprime_i : prime i).
      {
        apply prime_alt.
        split; [lia |].
        intros n Hn Hdivn.
        specialize (Hnodiv n).
        assert (2 <= n < i) by lia.
        specialize (Hnodiv H).
        destruct Hnodiv as [Hmod | Hle]; [| lia].
        apply Hmod.
        apply Z.mod_divide; lia.
      }
      constructor; auto.
    + simpl. lia.
    + rewrite Hquot_eq.
      rewrite Hquot in Hprod.
      simpl.
      nia.
    + intros k Hk.
      destruct (Z_le_gt_dec (a / i) k) as [Hle | Hgt].
      * right. exact Hle.
      * left.
        intro Hmod.
        apply Z.mod_divide in Hmod; try lia.
        assert (k | a).
        {
          rewrite Hquot.
          apply Z.divide_mul_r.
          exact Hmod.
        }
        specialize (Hnodiv k Hk).
        destruct Hnodiv as [Hmod_old | Hle]; [| lia].
        apply Hmod_old.
        apply Z.mod_divide; lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_1 : is_multiply_prime_entail_wit_4_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold mp_outer_inv in PreH9 |- *.
  destruct PreH9 as [Ha [l [Hlprime [Hlen [Hprod Hnodiv]]]]].
  split; [exact Ha |].
  exists l.
  repeat split; auto.
  intros k Hk.
  assert (Hcase : k < i \/ k = i) by lia.
  destruct Hcase as [Hlt | ->].
  - specialize (Hnodiv k).
    assert (2 <= k < i) by lia.
    exact (Hnodiv H).
  - left. exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_2 : is_multiply_prime_entail_wit_4_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold mp_outer_inv in PreH10 |- *.
  destruct PreH10 as [Ha [l [Hlprime [Hlen [Hprod Hnodiv]]]]].
  split; [exact Ha |].
  exists l.
  repeat split; auto.
  intros k Hk.
  assert (Hcase : k < i \/ k = i) by lia.
  destruct Hcase as [Hlt | ->].
  - specialize (Hnodiv k).
    assert (2 <= k < i) by lia.
    exact (Hnodiv H).
  - right. exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_1 : is_multiply_prime_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_75_spec_z.
  split.
  - lia.
  - intros [p1 [p2 [p3 [Hp1 [Hp2 [Hp3 Heq]]]]]].
    unfold mp_outer_inv in PreH10.
    destruct PreH10 as [Ha [l [Hlprime [Hlen [Hprod Hnodiv]]]]].
    assert (Haprime : prime a).
    {
      apply prime_alt.
      split; [lia |].
      intros n Hn Hdiv.
      assert (Hni : n < i) by nia.
      specialize (Hnodiv n).
      assert (2 <= n < i) by lia.
      specialize (Hnodiv H).
      destruct Hnodiv as [Hmod | Hle]; [| lia].
      apply Hmod.
      apply Z.mod_divide; lia.
    }
    destruct l as [|q1 [|q2 [|q3 rest]]].
    + simpl in Hlen, Hprod.
      subst a_pre.
      assert (Ha_div : (a | p1 * (p2 * p3))) by (exists 1; nia).
      pose proof (prime_mult _ Haprime _ _ Ha_div) as [Ha_p1 | Ha_p23].
      * pose proof (prime_div_prime _ _ Haprime Hp1 Ha_p1). subst p1.
        pose proof (prime_ge_2 p2 Hp2).
        pose proof (prime_ge_2 p3 Hp3).
        nia.
      * pose proof (prime_mult _ Haprime _ _ Ha_p23) as [Ha_p2 | Ha_p3].
        -- pose proof (prime_div_prime _ _ Haprime Hp2 Ha_p2). subst p2.
           pose proof (prime_ge_2 p1 Hp1).
           pose proof (prime_ge_2 p3 Hp3).
           nia.
        -- pose proof (prime_div_prime _ _ Haprime Hp3 Ha_p3). subst p3.
           pose proof (prime_ge_2 p1 Hp1).
           pose proof (prime_ge_2 p2 Hp2).
           nia.
    + simpl in Hlen, Hprod.
      inversion Hlprime as [|? ? Hq1prime Hrestprime]; subst.
      assert (Hq1_div : (q1 | p1 * (p2 * p3))) by (exists a; nia).
      pose proof (prime_mult _ Hq1prime _ _ Hq1_div) as [Hq1_p1 | Hq1_p23].
      * pose proof (prime_div_prime _ _ Hq1prime Hp1 Hq1_p1). subst p1.
        assert (Ha_div : (a | p2 * p3)) by (exists q1; nia).
        pose proof (prime_mult _ Haprime _ _ Ha_div) as [Ha_p2 | Ha_p3].
        -- pose proof (prime_div_prime _ _ Haprime Hp2 Ha_p2). subst p2.
           pose proof (prime_ge_2 q1 Hq1prime).
           pose proof (prime_ge_2 p3 Hp3).
           nia.
        -- pose proof (prime_div_prime _ _ Haprime Hp3 Ha_p3). subst p3.
           pose proof (prime_ge_2 q1 Hq1prime).
           pose proof (prime_ge_2 p2 Hp2).
           nia.
      * pose proof (prime_mult _ Hq1prime _ _ Hq1_p23) as [Hq1_p2 | Hq1_p3].
        -- pose proof (prime_div_prime _ _ Hq1prime Hp2 Hq1_p2). subst p2.
           assert (Ha_div : (a | p1 * p3)) by (exists q1; nia).
           pose proof (prime_mult _ Haprime _ _ Ha_div) as [Ha_p1 | Ha_p3].
           ++ pose proof (prime_div_prime _ _ Haprime Hp1 Ha_p1). subst p1.
              pose proof (prime_ge_2 q1 Hq1prime).
              pose proof (prime_ge_2 p3 Hp3).
              nia.
           ++ pose proof (prime_div_prime _ _ Haprime Hp3 Ha_p3). subst p3.
              pose proof (prime_ge_2 q1 Hq1prime).
              pose proof (prime_ge_2 p1 Hp1).
              nia.
        -- pose proof (prime_div_prime _ _ Hq1prime Hp3 Hq1_p3). subst p3.
           assert (Ha_div : (a | p1 * p2)) by (exists q1; nia).
           pose proof (prime_mult _ Haprime _ _ Ha_div) as [Ha_p1 | Ha_p2].
           ++ pose proof (prime_div_prime _ _ Haprime Hp1 Ha_p1). subst p1.
              pose proof (prime_ge_2 q1 Hq1prime).
              pose proof (prime_ge_2 p2 Hp2).
              nia.
           ++ pose proof (prime_div_prime _ _ Haprime Hp2 Ha_p2). subst p2.
              pose proof (prime_ge_2 q1 Hq1prime).
              pose proof (prime_ge_2 p1 Hp1).
              nia.
    + simpl in Hlen.
      lia.
    + inversion Hlprime as [|? ? Hq1prime Htail1]; subst.
      inversion Htail1 as [|? ? Hq2prime Htail2]; subst.
      inversion Htail2 as [|? ? Hq3prime _]; subst.
      assert (Hq1_div : (q1 | p1 * (p2 * p3))) by (exists (list_prod (q2 :: q3 :: rest) * a); nia).
      pose proof (prime_mult _ Hq1prime _ _ Hq1_div) as [Hq1_p1 | Hq1_p23].
      * pose proof (prime_div_prime _ _ Hq1prime Hp1 Hq1_p1). subst p1.
        assert (Hq2_div : (q2 | p2 * p3)) by (exists (list_prod (q3 :: rest) * a); nia).
        pose proof (prime_mult _ Hq2prime _ _ Hq2_div) as [Hq2_p2 | Hq2_p3].
        -- pose proof (prime_div_prime _ _ Hq2prime Hp2 Hq2_p2). subst p2.
           assert (Hq3_div : (q3 | p3)) by (exists (list_prod rest * a); nia).
           pose proof (prime_div_prime _ _ Hq3prime Hp3 Hq3_div). subst p3.
           pose proof (prime_ge_2 a Haprime).
           nia.
        -- pose proof (prime_div_prime _ _ Hq2prime Hp3 Hq2_p3). subst p3.
           assert (Hq3_div : (q3 | p2)) by (exists (list_prod rest * a); nia).
           pose proof (prime_div_prime _ _ Hq3prime Hp2 Hq3_div). subst p2.
           pose proof (prime_ge_2 a Haprime).
           nia.
      * pose proof (prime_mult _ Hq1prime _ _ Hq1_p23) as [Hq1_p2 | Hq1_p3].
        -- pose proof (prime_div_prime _ _ Hq1prime Hp2 Hq1_p2). subst p2.
           assert (Hq2_div : (q2 | p1 * p3)) by (exists (list_prod (q3 :: rest) * a); nia).
           pose proof (prime_mult _ Hq2prime _ _ Hq2_div) as [Hq2_p1 | Hq2_p3].
           ++ pose proof (prime_div_prime _ _ Hq2prime Hp1 Hq2_p1). subst p1.
              assert (Hq3_div : (q3 | p3)) by (exists (list_prod rest * a); nia).
              pose proof (prime_div_prime _ _ Hq3prime Hp3 Hq3_div). subst p3.
              pose proof (prime_ge_2 a Haprime).
              nia.
           ++ pose proof (prime_div_prime _ _ Hq2prime Hp3 Hq2_p3). subst p3.
              assert (Hq3_div : (q3 | p1)) by (exists (list_prod rest * a); nia).
              pose proof (prime_div_prime _ _ Hq3prime Hp1 Hq3_div). subst p1.
              pose proof (prime_ge_2 a Haprime).
              nia.
        -- pose proof (prime_div_prime _ _ Hq1prime Hp3 Hq1_p3). subst p3.
           assert (Hq2_div : (q2 | p1 * p2)) by (exists (list_prod (q3 :: rest) * a); nia).
           pose proof (prime_mult _ Hq2prime _ _ Hq2_div) as [Hq2_p1 | Hq2_p2].
           ++ pose proof (prime_div_prime _ _ Hq2prime Hp1 Hq2_p1). subst p1.
              assert (Hq3_div : (q3 | p2)) by (exists (list_prod rest * a); nia).
              pose proof (prime_div_prime _ _ Hq3prime Hp2 Hq3_div). subst p2.
              pose proof (prime_ge_2 a Haprime).
              nia.
           ++ pose proof (prime_div_prime _ _ Hq2prime Hp2 Hq2_p2). subst p2.
              assert (Hq3_div : (q3 | p1)) by (exists (list_prod rest * a); nia).
              pose proof (prime_div_prime _ _ Hq3prime Hp1 Hq3_div). subst p1.
              pose proof (prime_ge_2 a Haprime).
              nia.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_2 : is_multiply_prime_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_75_spec_z.
  split.
  - intros _.
    unfold mp_outer_inv in PreH10.
    destruct PreH10 as [Ha [l [Hlprime [Hlen [Hprod Hnodiv]]]]].
    assert (Haprime : prime a).
    {
      apply prime_alt.
      split; [lia |].
      intros n Hn Hdiv.
      assert (Hni : n < i) by nia.
      specialize (Hnodiv n).
      assert (2 <= n < i) by lia.
      specialize (Hnodiv H).
      destruct Hnodiv as [Hmod | Hle]; [| lia].
      apply Hmod.
      apply Z.mod_divide; lia.
    }
    destruct l as [|q1 [|q2 rest]]; simpl in Hlen; try lia.
    destruct rest; simpl in Hlen; try lia.
    inversion Hlprime as [|? ? Hq1prime Htail1]; subst.
    inversion Htail1 as [|? ? Hq2prime Htail2]; subst.
    inversion Htail2.
    exists q1, q2, a.
    repeat split; auto.
    simpl in Hprod.
    nia.
  - intros [p1 [p2 [p3 [Hp1 [Hp2 [Hp3 Hprod]]]]]].
    lia.
Qed.
