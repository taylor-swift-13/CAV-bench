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
From SimpleC.EE.CAV.verify_20260711_17483525900_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260711_17483525900_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p031_is_prime.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4_split_goal_1 : is_prime_safety_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_safety_wit_4_split_goal_2 : is_prime_safety_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof.
  unfold is_prime_safety_wit_4. left. intros.
  entailer!; nia.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_1 : is_prime_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_entail_wit_2_split_goal_2 : is_prime_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_is_prime_entail_wit_2_split_goal_3 : is_prime_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  unfold is_prime_entail_wit_2. right. intros.
  assert (HA : n_pre % 2 <> 0).
  { destruct (Z.eq_dec i 2) as [E|E].
    - rewrite <- E. exact PreH1.
    - apply PreH6. lia. }
  assert (HB : n_pre % (i + 1 - 1) <> 0).
  { replace (i + 1 - 1) with i by lia. exact PreH1. }
  assert (HC : (i + 1 - 1) * (i + 1 - 1) <= n_pre).
  { replace (i + 1 - 1) with i by lia. exact PreH2. }
  assert (HD : i + 1 <= 46340).
  { destruct (Z.eq_dec i 46340) as [E|E].
    - subst i. exfalso. apply PreH1.
      assert (Hn : n_pre = 46340 * 46340) by nia.
      rewrite Hn. apply Z.rem_mul. lia.
    - lia. }
  entailer!.
Qed.

Lemma proof_of_is_prime_return_wit_1_split_goal_1 : is_prime_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  unfold is_prime_return_wit_1. left. intros.
  entailer!.
  unfold problem_31_spec_z, IsPrime.
  split.
  2:{ intro. lia. }
  intro _Ht. clear _Ht.
  assert (Hm2 : (2 <= Z.to_nat n_pre)%nat).
  { replace 2%nat with (Z.to_nat 2) by reflexivity. apply Z2Nat.inj_le; lia. }
  assert (HII : (Z.to_nat i * Z.to_nat i > Z.to_nat n_pre)%nat).
  { rewrite <- Z2Nat.inj_mul by lia.
    apply (proj1 (Z2Nat.inj_lt n_pre (i * i) ltac:(lia) ltac:(nia))). lia. }
  split.
  { lia. }
  intros d Hd.
  destruct (Nat.eq_dec d 0) as [Hd0|Hd0].
  { subst d. rewrite Nat.mod_0_r in Hd. exfalso. lia. }
  destruct (Nat.eq_dec d 1) as [Hd1|Hd1].
  { left; exact Hd1. }
  destruct (Nat.eq_dec d (Z.to_nat n_pre)) as [Hdm|Hdm].
  { right; exact Hdm. }
  exfalso.
  assert (Hd2 : (2 <= d)%nat) by lia.
  pose proof (proj1 (Nat.Lcm0.mod_divide (Z.to_nat n_pre) d) Hd) as Hdvd.
  destruct Hdvd as [e He].
  assert (He0 : (e <> 0)%nat) by (intro Z0; subst e; simpl in He; lia).
  assert (He1 : (e <> 1)%nat) by (intro Z1; subst e; rewrite Nat.mul_1_l in He; lia).
  assert (He2 : (2 <= e)%nat) by lia.
  destruct (Nat.lt_ge_cases d (Z.to_nat i)) as [Hlt|Hge].
  - (* d < i ; smaller factor is d *)
    assert (Hk2 : 2 <= Z.of_nat d).
    { replace 2 with (Z.of_nat 2) by reflexivity. apply Nat2Z.inj_le; lia. }
    assert (Hki : Z.of_nat d < i).
    { rewrite <- (Z2Nat.id i) by lia. apply Nat2Z.inj_lt; lia. }
    apply (PreH5 (Z.of_nat d) (conj Hk2 Hki)).
    apply (proj2 (Z.rem_divide n_pre (Z.of_nat d) ltac:(lia))).
    exists (Z.of_nat e).
    rewrite <- Nat2Z.inj_mul.
    rewrite <- He.
    rewrite Z2Nat.id by lia. reflexivity.
  - (* d >= i, so complement e < i ; smaller factor is e *)
    assert (Hei : (e < Z.to_nat i)%nat).
    { destruct (Nat.lt_ge_cases e (Z.to_nat i)) as [Hlt2|Hge2]; [exact Hlt2 |].
      exfalso.
      assert (Z.to_nat i * Z.to_nat i <= e * d)%nat by (apply Nat.mul_le_mono; lia).
      lia. }
    assert (Hk2 : 2 <= Z.of_nat e).
    { replace 2 with (Z.of_nat 2) by reflexivity. apply Nat2Z.inj_le; lia. }
    assert (Hki : Z.of_nat e < i).
    { rewrite <- (Z2Nat.id i) by lia. apply Nat2Z.inj_lt; lia. }
    apply (PreH5 (Z.of_nat e) (conj Hk2 Hki)).
    apply (proj2 (Z.rem_divide n_pre (Z.of_nat e) ltac:(lia))).
    exists (Z.of_nat d).
    rewrite <- Nat2Z.inj_mul.
    replace (d * e)%nat with (e * d)%nat by lia.
    rewrite <- He.
    rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma proof_of_is_prime_return_wit_2_split_goal_1 : is_prime_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  unfold is_prime_return_wit_2. left. intros.
  entailer!.
  unfold problem_31_spec_z, IsPrime.
  split.
  - intro H. exfalso. apply H. reflexivity.
  - intro Hp. exfalso. destruct Hp as [Hgt Hdiv].
    pose proof (proj1 (Z.rem_divide n_pre i ltac:(lia)) PreH1) as Hdz.
    destruct Hdz as [z Hz].
    assert (0 <= z) by nia.
    assert (Hdvd : Nat.divide (Z.to_nat i) (Z.to_nat n_pre)).
    { exists (Z.to_nat z). rewrite Hz.
      rewrite Z2Nat.inj_mul by lia. reflexivity. }
    assert (Hmod : (Z.to_nat n_pre mod Z.to_nat i = 0)%nat).
    { rewrite Nat.Lcm0.mod_divide. exact Hdvd. }
    specialize (Hdiv (Z.to_nat i) Hmod).
    assert (2 <= Z.to_nat i)%nat as Hdi2.
    { replace 2%nat with (Z.to_nat 2) by reflexivity. apply Z2Nat.inj_le; lia. }
    assert (Z.to_nat i < Z.to_nat n_pre)%nat as Hdim.
    { apply (proj1 (Z2Nat.inj_lt i n_pre ltac:(lia) ltac:(lia))). nia. }
    destruct Hdiv; lia.
Qed.

Lemma proof_of_is_prime_return_wit_3_split_goal_1 : is_prime_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  unfold is_prime_return_wit_3. left. intros.
  entailer!.
  unfold problem_31_spec_z, IsPrime.
  assert (Z.to_nat n_pre <= 1)%nat as Hle.
  { replace 1%nat with (Z.to_nat 1) by reflexivity. apply Z2Nat.inj_le; lia. }
  split.
  - intro H. exfalso. apply H. reflexivity.
  - intros [Hgt _]. lia.
Qed.
