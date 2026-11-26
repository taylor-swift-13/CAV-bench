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
From SimpleC.EE.CAV.verify_20260706_11072314378_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260706_11072314378_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p013_greatest_common_divisor.
Local Open Scope sac.

(* Helper: when a > 0 and Z.rem b a = 0, Zgcd a b = a *)
Lemma gcd_rem_zero_eq : forall a b, a > 0 -> Z.rem b a = 0 -> Zgcd a b = a.
Proof.
  intros a b Ha Hrem.
  apply Z.rem_divide in Hrem; [|lia].
  assert (Hdvd_a: (a | a)) by apply Z.divide_refl.
  assert (Hdvd_b: (a | b)) by assumption.
  assert (Hgcd_dvd_a: (Zgcd a b | a)) by apply Z.gcd_divide_l.
  assert (Ha_dvd_gcd: (a | Zgcd a b)) by (apply Z.gcd_greatest; assumption).
  destruct (Z.divide_antisym (Zgcd a b) a Hgcd_dvd_a Ha_dvd_gcd) as [H | H].
  - assumption.
  - exfalso. assert (0 <= Zgcd a b) by apply Z.gcd_nonneg. lia.
Qed.

(* Helper: when b > 0 and Z.rem a b = 0, Zgcd a b = b *)
Lemma gcd_rem_zero_eq_r : forall a b, b > 0 -> Z.rem a b = 0 -> Zgcd a b = b.
Proof.
  intros a b Hb Hrem.
  apply Z.rem_divide in Hrem; [|lia].
  assert (Hdvd_b: (b | b)) by apply Z.divide_refl.
  assert (Hdvd_a: (b | a)) by assumption.
  assert (Hgcd_dvd_b: (Zgcd a b | b)) by apply Z.gcd_divide_r.
  assert (Hb_dvd_gcd: (b | Zgcd a b)) by (apply Z.gcd_greatest; assumption).
  destruct (Z.divide_antisym (Zgcd a b) b Hgcd_dvd_b Hb_dvd_gcd) as [H | H].
  - assumption.
  - exfalso. assert (0 <= Zgcd a b) by apply Z.gcd_nonneg. lia.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_1 : greatest_common_divisor_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_2 : greatest_common_divisor_entail_wit_2_1_split_goal_2.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  entailer!.
  all: try (pose proof Z.rem_bound_pos_pos b a ltac:(lia); lia).
  all: try (pose proof Z.gcd_rem b a ltac:(lia); congruence).
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_1 : greatest_common_divisor_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_2 : greatest_common_divisor_entail_wit_2_2_split_goal_2.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  try entailer!.
  all: try assumption.
  all: try (pose proof Z.rem_bound_pos_pos a b ltac:(lia); lia).
  all: try (pose proof Z.gcd_rem a b ltac:(lia); pose proof (Z.gcd_comm a b); congruence).
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1_split_goal_1 : greatest_common_divisor_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hgcdeq: Zgcd a b = a) by (apply gcd_rem_zero_eq; [assumption| assumption]).
  split.
  - apply Z.mod_divide; [lia|].
    rewrite <- Hgcdeq, PreH3.
    apply Z.gcd_divide_l.
  - split.
    + apply Z.mod_divide; [lia|].
      rewrite <- Hgcdeq, PreH3.
      apply Z.gcd_divide_r.
    + intros x Hx1 Hx2 Hx3.
      assert (Hxneq : x <> 0) by lia.
      apply Z.mod_divide in Hx1; [|exact Hxneq].
      apply Z.mod_divide in Hx2; [|exact Hxneq].
      destruct (Z.gcd_greatest a_pre b_pre x) as [k Hk].
      * exact Hx1.
      * exact Hx2.
      * assert (0 <= Zgcd a_pre b_pre) by apply Z.gcd_nonneg.
        rewrite <- PreH3 in Hk.
        rewrite Hgcdeq in Hk.
        assert (k >= 1) by nia.
        nia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2_split_goal_1 : greatest_common_divisor_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold problem_13_spec.
  assert (Hgcdeq: Zgcd a b = b) by (apply gcd_rem_zero_eq_r; [assumption| assumption]).
  split.
  - apply Z.mod_divide; [lia|].
    rewrite <- Hgcdeq, PreH3.
    apply Z.gcd_divide_l.
  - split.
    + apply Z.mod_divide; [lia|].
      rewrite <- Hgcdeq, PreH3.
      apply Z.gcd_divide_r.
    + intros x Hx1 Hx2 Hx3.
      assert (Hxneq : x <> 0) by lia.
      apply Z.mod_divide in Hx1; [|exact Hxneq].
      apply Z.mod_divide in Hx2; [|exact Hxneq].
      destruct (Z.gcd_greatest a_pre b_pre x) as [k Hk].
      * exact Hx1.
      * exact Hx2.
      * assert (0 <= Zgcd a_pre b_pre) by apply Z.gcd_nonneg.
        rewrite <- PreH3 in Hk.
        rewrite Hgcdeq in Hk.
        assert (k >= 1) by nia.
        nia.
Qed.
