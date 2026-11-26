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
From SimpleC.EE.CAV.verify_20260706_1103582947_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260706_1103582947_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  all: try apply store_int_undef_store_int.
  all: try (pose proof Z.rem_bound_pos_pos b a (ltac:(lia)) (ltac:(lia)) as Hb;
            destruct Hb as [Hb1 Hb2]; lia).
  all: try (pose proof Z.rem_bound_pos_pos a b (ltac:(lia)) (ltac:(lia)) as Hb;
            destruct Hb as [Hb1 Hb2]; lia).
  all: try (assert (a <> 0) by lia; pose proof Z.gcd_rem b a H as Hrem;
            rewrite Hrem, PreH3; reflexivity).
  all: try (assert (b <> 0) by lia; pose proof Z.gcd_rem a b H as Hrem;
            rewrite Hrem, Z.gcd_comm, PreH3; reflexivity).
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  all: try apply store_int_undef_store_int.
  all: try (pose proof Z.rem_bound_pos_pos b a (ltac:(lia)) (ltac:(lia)) as Hb;
            destruct Hb as [Hb1 Hb2]; lia).
  all: try (pose proof Z.rem_bound_pos_pos a b (ltac:(lia)) (ltac:(lia)) as Hb;
            destruct Hb as [Hb1 Hb2]; lia).
  all: try (assert (a <> 0) by lia; pose proof Z.gcd_rem b a H as Hrem;
            rewrite Hrem, PreH3; reflexivity).
  all: try (assert (b <> 0) by lia; pose proof Z.gcd_rem a b H as Hrem;
            rewrite Hrem, Z.gcd_comm, PreH3; reflexivity).
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  pre_process.
  entailer!.
  assert (Zgcd a b = a). {
    apply Z.gcd_unique; [lia | apply Z.divide_refl |
      pose proof (Z.rem_divide b a (ltac:(lia))) as Hiff; apply Hiff; exact PreH1 |
      intros q Hqa Hqb; assumption]. }
  assert (a = Zgcd a_pre b_pre) by (rewrite <- PreH3, H; reflexivity).
  unfold p013_greatest_common_divisor.problem_13_spec.
  split; [|split].
  - apply Z.mod_divide; [lia | rewrite H0; apply Z.gcd_divide_l].
  - apply Z.mod_divide; [lia | rewrite H0; apply Z.gcd_divide_r].
  - intros x Hax Hbx Hxpos.
    assert (x | a_pre) by (apply (proj1 (Z.mod_divide a_pre x (ltac:(lia)))); assumption).
    assert (x | b_pre) by (apply (proj1 (Z.mod_divide b_pre x (ltac:(lia)))); assumption).
    assert (x | a) by (rewrite H0; apply Z.gcd_greatest; assumption).
    apply Z.divide_pos_le; [lia | assumption].
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  pre_process.
  entailer!.
  assert (Zgcd a b = b). {
    apply Z.gcd_unique; [lia |
      pose proof (Z.rem_divide a b (ltac:(lia))) as Hiff; apply Hiff; exact PreH1 |
      apply Z.divide_refl |
      intros q Hqa Hqb; assumption]. }
  assert (b = Zgcd a_pre b_pre) by (rewrite <- PreH3, H; reflexivity).
  unfold p013_greatest_common_divisor.problem_13_spec.
  split; [|split].
  - apply Z.mod_divide; [lia | rewrite H0; apply Z.gcd_divide_l].
  - apply Z.mod_divide; [lia | rewrite H0; apply Z.gcd_divide_r].
  - intros x Hax Hbx Hxpos.
    assert (x | a_pre) by (apply (proj1 (Z.mod_divide a_pre x (ltac:(lia)))); assumption).
    assert (x | b_pre) by (apply (proj1 (Z.mod_divide b_pre x (ltac:(lia)))); assumption).
    assert (x | b) by (rewrite H0; apply Z.gcd_greatest; assumption).
    apply Z.divide_pos_le; [lia | assumption].
Qed.
