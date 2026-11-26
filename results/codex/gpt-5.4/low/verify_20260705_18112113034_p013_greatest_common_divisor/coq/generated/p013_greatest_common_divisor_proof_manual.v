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
From SimpleC.EE.CAV.verify_20260705_18112113034_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260705_18112113034_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_1 : greatest_common_divisor_entail_wit_2_1_split_goal_1.
Proof.
  pre_process.
  assert (Hpos : (b % ( a )) > 0).
  {
    assert (0 <= Z.rem b a < a) by (apply Z.rem_bound_pos; lia).
    assert (0 <> b % ( a ) /\ 0 <= b % ( a )).
    { split.
      - intro Heq. apply PreH1. lia.
      - lia. }
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_2 : greatest_common_divisor_entail_wit_2_1_split_goal_2.
Proof.
  pre_process.
  assert (Hgcd : Zgcd (b % ( a )) a = Zgcd a_pre b_pre).
  {
    transitivity (Zgcd a b).
    - exact (Z.gcd_rem b a ltac:(lia)).
    - exact PreH3.
  }
  entailer!.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hgcd : Zgcd (b % ( a )) a = Zgcd a_pre b_pre).
  {
    transitivity (Zgcd a b).
    - exact (Z.gcd_rem b a ltac:(lia)).
    - exact PreH3.
  }
  entailer!; [
    assert (0 <= Z.rem b a < a) by (apply Z.rem_bound_pos; lia);
    assert (0 <> b % ( a ) /\ 0 <= b % ( a )) by
      (split; [intro Heq; apply PreH1; lia | lia]);
    destruct H0 as [Hneq Hnonneg];
    destruct (Z_le_gt_dec (b % ( a )) 0) as [Hle | Hgt];
    [exfalso; apply Hneq; lia | exact Hgt]
  | sep_apply store_int_undef_store_int; entailer! ].
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_1 : greatest_common_divisor_entail_wit_2_2_split_goal_1.
Proof.
  pre_process.
  assert (Hpos : (a % ( b )) > 0).
  {
    assert (0 <= Z.rem a b < b) by (apply Z.rem_bound_pos; lia).
    assert (0 <> a % ( b ) /\ 0 <= a % ( b )).
    { split.
      - intro Heq. apply PreH1. lia.
      - lia. }
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_2 : greatest_common_divisor_entail_wit_2_2_split_goal_2.
Proof.
  pre_process.
  assert (Hgcd : Zgcd (a % ( b )) b = Zgcd a_pre b_pre).
  {
    transitivity (Zgcd b a).
    - exact (Z.gcd_rem a b ltac:(lia)).
    - rewrite Z.gcd_comm.
      exact PreH3.
  }
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hgcd : Zgcd (a % ( b )) b = Zgcd a_pre b_pre).
  {
    transitivity (Zgcd b a).
    - exact (Z.gcd_rem a b ltac:(lia)).
    - rewrite Z.gcd_comm.
      exact PreH3.
  }
  entailer!; [
    assert (0 <= Z.rem a b < b) by (apply Z.rem_bound_pos; lia);
    assert (0 <> a % ( b ) /\ 0 <= a % ( b )) by
      (split; [intro Heq; apply PreH1; lia | lia]);
    destruct H0 as [Hneq Hnonneg];
    destruct (Z_le_gt_dec (a % ( b )) 0) as [Hle | Hgt];
    [exfalso; apply Hneq; lia | exact Hgt]
  | sep_apply store_int_undef_store_int; entailer! ].
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1_split_goal_1 : greatest_common_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  assert (Hspec : problem_13_spec a_pre b_pre a).
  {
    unfold problem_13_spec.
    split.
    - exact PreH1.
    - split.
      + rewrite Z.mod_small; lia.
      + intros x Hx1 Hx2 Hxpos.
        rewrite <- PreH1 in Hx2.
        apply Z.mod_divide in Hx1; try lia.
        apply Z.mod_divide in Hx2; try lia.
        destruct Hx1 as [ka Hka].
        destruct Hx2 as [kb Hkb].
        subst a b.
        nia.
  }
  entailer!.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  pre_process.
  assert (Hspec : problem_13_spec a_pre b_pre a).
  {
    unfold problem_13_spec.
    split.
    - exact PreH1.
    - split.
      + rewrite Z.mod_small; lia.
      + intros x Hx1 Hx2 Hxpos.
        rewrite <- PreH1 in Hx2.
        apply Z.mod_divide in Hx1; try lia.
        apply Z.mod_divide in Hx2; try lia.
        destruct Hx1 as [ka Hka].
        destruct Hx2 as [kb Hkb].
        subst a b.
        nia.
  }
  entailer!.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2_split_goal_1 : greatest_common_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process.
  assert (Hspec : problem_13_spec a_pre b_pre b).
  {
    unfold problem_13_spec.
    split.
    - rewrite Z.mod_small; lia.
    - split.
      + exact PreH1.
      + intros x Hx1 Hx2 Hxpos.
        rewrite <- PreH1 in Hx1.
        apply Z.mod_divide in Hx1; try lia.
        apply Z.mod_divide in Hx2; try lia.
        destruct Hx1 as [ka Hka].
        destruct Hx2 as [kb Hkb].
        subst a b.
        nia.
  }
  entailer!.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  pre_process.
  assert (Hspec : problem_13_spec a_pre b_pre b).
  {
    unfold problem_13_spec.
    split.
    - rewrite Z.mod_small; lia.
    - split.
      + exact PreH1.
      + intros x Hx1 Hx2 Hxpos.
        rewrite <- PreH1 in Hx1.
        apply Z.mod_divide in Hx1; try lia.
        apply Z.mod_divide in Hx2; try lia.
        destruct Hx1 as [ka Hka].
        destruct Hx2 as [kb Hkb].
        subst a b.
        nia.
  }
  entailer!.
Qed.
