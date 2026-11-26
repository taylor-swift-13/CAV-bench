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
From SimpleC.EE.CAV.verify_20260609_1406038986_p085_add Require Import p085_add_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p085_add.
Local Open Scope sac.

Lemma proof_of_p085_add_safety_wit_3 : p085_add_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  assert (H2i : 2 * i <= lst_size).
  { apply Z.le_trans with (m := 2 * Z.quot lst_size 2).
    - apply Z.mul_le_mono_nonneg_l; [lia|].
      assumption.
    - assert (Hnonneg : 0 <= lst_size) by (rewrite H1; apply Zlength_nonneg).
      pose proof (Z.mul_quot_le lst_size 2 Hnonneg ltac:(lia)) as Hq.
      lia.
  }
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  repeat split; try lia; try entailer!.
Qed.

Lemma proof_of_p085_add_safety_wit_4 : p085_add_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  assert (H2i : 2 * i <= lst_size).
  { apply Z.le_trans with (m := 2 * Z.quot lst_size 2).
    - apply Z.mul_le_mono_nonneg_l; [lia|].
      assumption.
    - assert (Hnonneg : 0 <= lst_size) by (rewrite H1; apply Zlength_nonneg).
      pose proof (Z.mul_quot_le lst_size 2 Hnonneg ltac:(lia)) as Hq.
      lia.
  }
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  repeat split; try lia; try entailer!.
Qed.

Lemma proof_of_p085_add_safety_wit_14 : p085_add_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  assert (H2i : 2 * i <= lst_size).
  { apply Z.le_trans with (m := 2 * Z.quot lst_size 2).
    - apply Z.mul_le_mono_nonneg_l; [lia|].
      assumption.
    - assert (Hnonneg : 0 <= lst_size) by (rewrite H1; apply Zlength_nonneg).
      pose proof (Z.mul_quot_le lst_size 2 Hnonneg ltac:(lia)) as Hq.
      lia.
  }
  match goal with
  | Hrange : add_int_range lv |- _ =>
      pose proof (Hrange i ltac:(lia) ltac:(lia)) as Hbounds
  end.
  destruct Hbounds as [Hsum Hnext].
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  repeat split; try lia; try entailer!.
Qed.

Lemma proof_of_p085_add_entail_wit_1 : p085_add_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  repeat split; try lia; try cbn [problem_85_spec sum_even_at_odd_upto sum_even_at_odd_upto_nat]; try reflexivity; try entailer!.
Qed.

Lemma proof_of_p085_add_entail_wit_2_1 : p085_add_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  assert (H2i : 2 * i <= lst_size).
  { apply Z.le_trans with (m := 2 * Z.quot lst_size 2).
    - apply Z.mul_le_mono_nonneg_l; [lia|].
      assumption.
    - assert (Hnonneg : 0 <= lst_size) by (rewrite H1; apply Zlength_nonneg).
      pose proof (Z.mul_quot_le lst_size 2 Hnonneg ltac:(lia)) as Hq.
      lia.
  }
  repeat split; try lia; try entailer!.
  - cbn [sum_even_at_odd_upto sum_even_at_odd_upto_nat].
    rewrite Z2Nat.inj_add by lia.
    rewrite Z2Nat.id by lia.
    simpl.
    match goal with
    | H : (Z.rem (Znth ((i * 2) + 1) lv 0) 2) = 0 |- _ =>
        apply Z.eqb_eq in H;
        rewrite H;
        reflexivity
    end.
Qed.

Lemma proof_of_p085_add_entail_wit_2_2 : p085_add_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  assert (H2i : 2 * i <= lst_size).
  { apply Z.le_trans with (m := 2 * (lst_size / 2)).
    - apply Z.mul_le_mono_nonneg_l; [lia|].
      match goal with
      | H : i <= lst_size / 2 |- _ => exact H
      end.
    - apply Z.mul_div_le; lia.
  }
  repeat split; try lia; try entailer!.
  - cbn [sum_even_at_odd_upto sum_even_at_odd_upto_nat].
    rewrite Z2Nat.inj_add by lia.
    rewrite Z2Nat.id by lia.
    simpl.
    match goal with
    | H : (Z.rem (Znth ((i * 2) + 1) lv 0) 2) <> 0 |- _ =>
        apply Z.eqb_neq in H;
        rewrite H;
        reflexivity
    end.
Qed.

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  split_pures.
  assert (Hlen : lst_size = Zlength lv).
  { match goal with
    | H : lst_size = Zlength lv |- _ => exact H
    end.
  }
  rewrite Hlen in *.
  assert (H2i : 2 * i <= Zlength lv).
  { apply Z.le_trans with (m := 2 * Z.quot (Zlength lv) 2).
    - apply Z.mul_le_mono_nonneg_l; [lia|].
      assumption.
    - assert (Hnonneg : 0 <= Zlength lv) by apply Zlength_nonneg.
      pose proof (Z.mul_quot_le (Zlength lv) 2 Hnonneg ltac:(lia)) as Hq.
      lia.
  }
  assert (Hi : i = Zlength lv / 2).
  { assert (Hrng : 0 <= Zlength lv - 2 * i < 2) by lia.
    assert (Heq : Zlength lv = 2 * i + (Zlength lv - 2 * i)) by lia.
    pose proof (Z.div_unique (Zlength lv) 2 i (Zlength lv - 2 * i)) as Hdiv.
    specialize (Hdiv (or_introl Hrng) Heq).
    exact Hdiv.
  }
  subst i.
  repeat split; try lia; try cbn [problem_85_spec sum_even_at_odd_upto sum_even_at_odd_upto_nat]; try reflexivity; try entailer!.
Qed.
