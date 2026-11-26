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
From SimpleC.EE.CAV.verify_20260711_05292625992_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260711_05292625992_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p024_largest_divisor.
Local Open Scope sac.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_1 : largest_divisor_safety_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_2 : largest_divisor_safety_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof.
  unfold largest_divisor_safety_wit_2.
  left.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_1 : largest_divisor_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_2 : largest_divisor_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  unfold largest_divisor_entail_wit_2.
  left.
  pre_process.
  assert (Hlt : i + 1 <= 46340).
  { destruct (Z.eq_dec i 46340) as [Heq | Hne]; [ exfalso | lia ].
    apply PreH1.
    replace n_pre with (i * i) by nia.
    apply Z.rem_mul. lia. }
  assert (Hfa : forall k : Z, 2 <= k /\ k < i + 1 -> Z.rem n_pre k <> 0).
  { intros k [Hk1 Hk2].
    destruct (Z.eq_dec k i) as [-> | Hne].
    - exact PreH1.
    - apply PreH5. lia. }
  entailer!.
Qed.

Lemma proof_of_largest_divisor_return_wit_1_split_goal_1 : largest_divisor_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  unfold largest_divisor_return_wit_1.
  left.
  pre_process.
  entailer!.
  assert (Hdiv : forall d : Z, 2 <= d -> (d | n_pre) -> i <= d).
  { intros d Hd2 Hdvd.
    destruct (Z_le_gt_dec i d) as [Hge | Hlt']; [ exact Hge | exfalso ].
    apply (PreH4 d ltac:(lia)).
    apply (proj2 (Z.rem_divide n_pre d ltac:(lia))). exact Hdvd. }
  unfold problem_24_spec_z, problem_24_spec.
  split; [| split].
  - change (Z.to_nat 1) with 1%nat. apply Nat.mod_1_r.
  - change (Z.to_nat 1) with 1%nat. lia.
  - intros j [Hj0 HjN] Hjmod.
    change (Z.to_nat 1) with 1%nat.
    destruct (Nat.eq_dec j 1) as [-> | Hjne]; [ lia | exfalso ].
    apply Nat.Div0.mod_divides in Hjmod. destruct Hjmod as [c Hc].
    assert (HnJC : n_pre = Z.of_nat j * Z.of_nat c).
    { rewrite <- Nat2Z.inj_mul. rewrite <- Hc. rewrite Z2Nat.id by lia. reflexivity. }
    assert (HJ1 : 1 <= Z.of_nat j) by lia.
    assert (HJn : Z.of_nat j < n_pre) by lia.
    assert (HJ2 : 2 <= Z.of_nat j) by lia.
    assert (HC2 : 2 <= Z.of_nat c) by nia.
    assert (HiJ : i <= Z.of_nat j).
    { apply Hdiv; [ lia | exists (Z.of_nat c); nia ]. }
    assert (HiC : i <= Z.of_nat c).
    { apply Hdiv; [ lia | exists (Z.of_nat j); nia ]. }
    nia.
Qed.

Lemma proof_of_largest_divisor_return_wit_2_split_goal_1 : largest_divisor_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  unfold largest_divisor_return_wit_2.
  left.
  pre_process.
  entailer!.
  assert (Hdiv : forall d : Z, 2 <= d -> (d | n_pre) -> i <= d).
  { intros d Hd2 Hdvd.
    destruct (Z_le_gt_dec i d) as [Hge | Hlt']; [ exact Hge | exfalso ].
    apply (PreH5 d ltac:(lia)).
    apply (proj2 (Z.rem_divide n_pre d ltac:(lia))). exact Hdvd. }
  assert (Hnq : n_pre = i * (n_pre ÷ i)).
  { apply (proj2 (Z.quot_exact n_pre i ltac:(lia))). exact PreH1. }
  assert (Hqi : i <= n_pre ÷ i) by nia.
  assert (Hqlt : n_pre ÷ i < n_pre) by nia.
  unfold problem_24_spec_z, problem_24_spec.
  split; [| split].
  - apply (proj2 (Nat.Div0.mod_divides (Z.to_nat n_pre) (Z.to_nat (n_pre ÷ i)))).
    exists (Z.to_nat i).
    rewrite <- Z2Nat.inj_mul by lia.
    f_equal. nia.
  - lia.
  - intros j [Hj0 HjN] Hjmod.
    apply Nat.Div0.mod_divides in Hjmod. destruct Hjmod as [c Hc].
    assert (HnJC : n_pre = Z.of_nat j * Z.of_nat c).
    { rewrite <- Nat2Z.inj_mul. rewrite <- Hc. rewrite Z2Nat.id by lia. reflexivity. }
    assert (HJ1 : 1 <= Z.of_nat j) by lia.
    assert (HJn : Z.of_nat j < n_pre) by lia.
    assert (HC2 : 2 <= Z.of_nat c) by nia.
    assert (HiC : i <= Z.of_nat c).
    { apply Hdiv; [ lia | exists (Z.of_nat j); nia ]. }
    assert (HJq : Z.of_nat j <= n_pre ÷ i) by nia.
    lia.
Qed.
