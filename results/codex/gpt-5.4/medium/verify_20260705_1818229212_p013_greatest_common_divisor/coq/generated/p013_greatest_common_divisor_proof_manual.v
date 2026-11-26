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
From SimpleC.EE.CAV.verify_20260705_1818229212_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260705_1818229212_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260705_1818229212_p013_greatest_common_divisor Require Import coins_13.
Local Open Scope sac.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_1 : greatest_common_divisor_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_2 : greatest_common_divisor_entail_wit_2_1_split_goal_2.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  right.
  pre_process.
  entailer!.
  - rewrite (Z.gcd_rem b a ltac:(lia)).
    exact PreH3.
  - pose proof (Z.rem_bound_pos_pos b a ltac:(lia) ltac:(lia)) as Hbound.
    destruct (Z.eq_dec (b % ( a )) 0) as [Heq | Hneq].
    + exfalso; apply PreH1; exact Heq.
    + destruct Hbound as [Hge _].
      nia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_1 : greatest_common_divisor_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_2 : greatest_common_divisor_entail_wit_2_2_split_goal_2.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  right.
  pre_process.
  entailer!.
  - rewrite (Z.gcd_rem a b ltac:(lia)).
    rewrite (Z.gcd_comm b a).
    exact PreH3.
  - pose proof (Z.rem_bound_pos_pos a b ltac:(lia) ltac:(lia)) as Hbound.
    destruct (Z.eq_dec (a % ( b )) 0) as [Heq | Hneq].
    + exfalso; apply PreH1; exact Heq.
    + destruct Hbound as [Hge _].
      nia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1_split_goal_1 : greatest_common_divisor_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  pre_process.
  entailer!.
  assert (Hg : a = Zgcd a b).
  {
    symmetry.
    rewrite <- (Z.gcd_rem b a ltac:(lia)).
    rewrite PreH1.
    rewrite Z.gcd_0_l.
    lia.
  }
  assert (Hga : a = Zgcd a_pre b_pre).
  { rewrite Hg, PreH3. reflexivity. }
  unfold problem_13_spec.
  repeat split.
  - destruct (Z.gcd_divide_l a_pre b_pre) as [k Hk].
    rewrite Hk.
    replace a with (Zgcd a_pre b_pre) by (symmetry; exact Hga).
    apply Z.mod_mul; lia.
  - destruct (Z.gcd_divide_r a_pre b_pre) as [k Hk].
    rewrite Hk.
    replace a with (Zgcd a_pre b_pre) by (symmetry; exact Hga).
    apply Z.mod_mul; lia.
  - intros x Hmoda Hmodb Hxpos.
    apply Z.mod_divide in Hmoda; [| lia].
    apply Z.mod_divide in Hmodb; [| lia].
    pose proof (Z.gcd_greatest a_pre b_pre x Hmoda Hmodb) as Hdiv.
    unfold Z.divide in Hdiv.
    destruct Hdiv as [k Hk].
    rewrite <- Hga in Hk.
    assert (k >= 1) by lia.
    nia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2_split_goal_1 : greatest_common_divisor_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  pre_process.
  entailer!.
  assert (Hg : b = Zgcd a b).
  {
    symmetry.
    rewrite Z.gcd_comm.
    rewrite <- (Z.gcd_rem a b ltac:(lia)).
    rewrite PreH1.
    rewrite Z.gcd_0_l.
    lia.
  }
  assert (Hgb : b = Zgcd a_pre b_pre).
  { rewrite Hg, PreH3. reflexivity. }
  unfold problem_13_spec.
  repeat split.
  - destruct (Z.gcd_divide_l a_pre b_pre) as [k Hk].
    rewrite Hk.
    replace b with (Zgcd a_pre b_pre) by (symmetry; exact Hgb).
    apply Z.mod_mul; lia.
  - destruct (Z.gcd_divide_r a_pre b_pre) as [k Hk].
    rewrite Hk.
    replace b with (Zgcd a_pre b_pre) by (symmetry; exact Hgb).
    apply Z.mod_mul; lia.
  - intros x Hmoda Hmodb Hxpos.
    apply Z.mod_divide in Hmoda; [| lia].
    apply Z.mod_divide in Hmodb; [| lia].
    pose proof (Z.gcd_greatest a_pre b_pre x Hmoda Hmodb) as Hdiv.
    unfold Z.divide in Hdiv.
    destruct Hdiv as [k Hk].
    rewrite <- Hgb in Hk.
    assert (k >= 1) by lia.
    nia.
Qed.
