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
From SimpleC.EE.CAV.verify_20260722_09291127141_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
From SimpleC.EE.CAV.verify_20260722_09291127141_p059_largest_prime_factor Require Import p059_largest_prime_factor_proof_auto.
From SimpleC.EE.CAV.verify_20260722_09291127141_p059_largest_prime_factor Require Import p059_largest_prime_factor_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

Lemma proof_of_largest_prime_factor_safety_wit_5 : largest_prime_factor_safety_wit_5.
Proof.
  pre_process. entailer!. unfold lpf_while_inv in *. lia.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_6 : largest_prime_factor_safety_wit_6.
Proof.
  pre_process. entailer!. unfold lpf_while_inv in *. lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Proof.
  pre_process. entailer!. unfold lpf_inv. repeat split.
  - lia.
  - apply Z_mod_same_full.
  - intros. lia.
  - intros. lia.
  - intros. assumption.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Proof.
  pre_process. entailer!.
  unfold lpf_while_inv, lpf_inv in *.
  destruct PreH5 as [Ha [Hb [Hc [Hd He]]]].
  assert (Hconv : n ÷ i = Z.div n i) by (apply Z.quot_div_nonneg; lia).
  rewrite Hconv in PreH1.
  pose proof (Z.div_mod n i ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound n i ltac:(lia)) as Hmb.
  repeat split; try assumption; try lia.
  - nia.
  - nia.
  - intros q Hq Hqgti Hdq. apply (He q Hq ltac:(lia) Hdq).
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_1 : largest_prime_factor_entail_wit_3_1.
Proof.
  pre_process. entailer!.
  unfold lpf_inv, lpf_while_inv in *.
  destruct PreH4 as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  pose proof (Z.rem_mod_nonneg n i ltac:(lia) ltac:(lia)) as Hm.
  rewrite Hm in PreH1.
  repeat split; try assumption; try lia.
  - intros p Hp H2p Hplti1.
    destruct (Z_lt_le_dec p i) as [Hplti | Hpeqi].
    + apply H5; assumption.
    + assert (p = i) by lia. subst.
      left. intro Hdiv.
      apply (proj2 (Z.mod_divide n i ltac:(lia))) in Hdiv.
      exact (PreH1 Hdiv).
  - intros p Hp H2p Hplti1 Hndiv.
    destruct (Z_lt_le_dec p i) as [Hplti | Hpeqi].
    + apply H6; assumption.
    + assert (p = i) by lia. lia.
  - intros q Hq Hqgei1 Hd. apply H7; [exact Hq | lia | exact Hd].
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_2 : largest_prime_factor_entail_wit_3_2.
Proof.
  pre_process. entailer!.
  unfold lpf_inv, lpf_while_inv in *.
  destruct PreH5 as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; try assumption; try lia.
  - intros p Hp H2p Hplti1.
    destruct (Z_lt_le_dec p i) as [Hplti | Hpeqi].
    + apply H5; assumption.
    + assert (p = i) by lia. subst.
      right. lia.
  - intros p Hp H2p Hplti1 Hndiv.
    destruct (Z_lt_le_dec p i) as [Hplti | Hpeqi].
    + apply H6; assumption.
    + assert (p = i) by lia. lia.
  - intros q Hq Hqgei1 Hd. apply H7; [exact Hq | lia | exact Hd].
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4 : largest_prime_factor_entail_wit_4.
Proof.
  pre_process. entailer!.
  unfold lpf_while_inv in *.
  destruct PreH5 as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  pose proof (Z.rem_mod_nonneg n i ltac:(lia) ltac:(lia)) as Hm.
  rewrite Hm in PreH2.
  pose proof (Z.quot_div_nonneg n i ltac:(lia) ltac:(lia)) as Hd.
  rewrite Hd in *.
  assert (Hinz : i <> 0) by lia.
  pose proof (proj2 (Z.div_exact n i Hinz)) as Hdivex.
  apply Hdivex in PreH2.
  assert (Hmdivn : Z.divide (Z.div n i) n) by (exists i; lia).
  assert (Hmge2 : 2 <= Z.div n i) by nia.
  assert (Hmle : Z.div n i <= n) by (apply Z.divide_pos_le; [lia | exact Hmdivn]).
  repeat split; try assumption; try lia.
  - exact Hmge2.
  - apply (div_ge_i_from_inv n i ltac:(lia) ltac:(lia) PreH2
           ltac:(fun p Hp H2p Hplti => H5 p Hp H2p Hplti)).
  - assert (Hnnz : n <> 0) by lia.
    apply (proj1 (Z.mod_divide n_pre n Hnnz)) in H4.
    pose proof (Z.divide_trans (Z.div n i) n n_pre Hmdivn H4) as Hmdivnp.
    assert (Hmnez : Z.div n i <> 0) by lia.
    apply (proj2 (Z.mod_divide n_pre (Z.div n i) Hmnez)).
    exact Hmdivnp.
  - intros p Hp H2p Hplti Hdivm.
    pose proof (Z.divide_trans p (Z.div n i) n Hdivm Hmdivn) as Hpdivn.
    destruct (H5 p Hp H2p Hplti) as [Hndivpn | Hneqp].
    + exfalso. exact (Hndivpn Hpdivn).
    + right.
      pose proof (Z.divide_pos_le p (Z.div n i) ltac:(lia) Hdivm) as Hple.
      pose proof (Z.divide_pos_le (Z.div n i) n ltac:(lia) Hmdivn) as Hmle2.
      lia.
  - intros p Hp H2p Hplti Hndivm.
    pose proof (div_ge_i_from_inv n i ltac:(lia) ltac:(lia) PreH2
                 ltac:(fun p Hp H2p Hplti => H5 p Hp H2p Hplti)) as Hilem.
    lia.
  - intros q Hq Hqgti Hdqnp.
    pose proof (H7 q Hq ltac:(lia) Hdqnp) as Hdqn.
    rewrite PreH2 in Hdqn.
    destruct (prime_mult q Hq i (Z.div n i) Hdqn) as [Hdqi | Hdqm].
    + exfalso. pose proof (Z.divide_pos_le q i ltac:(lia) Hdqi) as Hqlei. lia.
    + exact Hdqm.
Qed.

Lemma proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.
Proof.
  pre_process. entailer!.
  assert (Hconv : n ÷ i = Z.div n i) by (apply Z.quot_div_nonneg; lia).
  rewrite Hconv in PreH1.
  unfold problem_59_spec, lpf_inv in *.
  destruct PreH5 as [Ha [Hb [Hc [Hd He]]]].
  repeat split.
  - apply (prime_from_inv n i ltac:(lia) ltac:(lia)
           ltac:(fun p Hp H2p Hplti => Hc p Hp H2p Hplti) PreH1).
  - apply (proj1 (Z.mod_divide n_pre n ltac:(lia))). exact Hb.
  - intros q [Hq Hdq].
    destruct (Z_lt_le_dec q i) as [Hqlti | Hqgei].
    + assert (Hqge2 : 2 <= q) by (apply prime_ge_2; exact Hq).
      destruct (Hc q Hq Hqge2 Hqlti) as [Hndivqn | Hneqq].
      * apply (Hd q Hq Hqge2 Hqlti Hndivqn).
      * lia.
    + pose proof (He q Hq ltac:(lia) Hdq) as Hdqn.
      assert (Hnprime : prime n).
      { apply (prime_from_inv n i ltac:(lia) ltac:(lia)
               ltac:(fun p Hp H2p Hplti => Hc p Hp H2p Hplti) PreH1). }
      pose proof (prime_div_prime q n Hq Hnprime Hdqn) as Hqn.
      lia.
Qed.
