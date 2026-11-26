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
From SimpleC.EE.CAV.verify_20260714_10033130711_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p121_solutions.
Local Open Scope sac.

(** Helper lemma: sum_odd_at_even_upto_nat stabilizes after 2*n >= Zlength lv *)
Lemma sum_odd_at_even_upto_nat_stable n m lv :
  (n <= m)%nat ->
  2 * Z.of_nat n >= Zlength lv ->
  sum_odd_at_even_upto_nat m lv = sum_odd_at_even_upto_nat n lv.
Proof.
  intros Hle Hbound.
  induction Hle as [|m' Hle IH].
  - reflexivity.
  - rewrite <- IH.
    unfold sum_odd_at_even_upto_nat at 1.
    lazy iota.
    lazy beta.
    apply Nat2Z.inj_le in Hle.
    assert (Hoverflow : 2 * Z.of_nat m' >= Zlength lv) by lia.
    rewrite Znth_overflow with (d := 0) by lia.
    change (Z.rem 0 2) with 0.
    reflexivity.
Qed.

(** Helper lemma: sum_odd_at_even_upto stabilizes when 2*i >= Zlength lv *)
Lemma sum_odd_at_even_upto_stable i lv :
  0 <= i ->
  2 * i >= Zlength lv ->
  sum_odd_at_even_upto i lv = sum_odd_at_even_upto (Zlength lv) lv.
Proof.
  intros Hi Hineq.
  unfold sum_odd_at_even_upto.
  pose proof (Zlength_nonneg lv) as Hlen.
  destruct (Nat.le_ge_cases (Z.to_nat i) (Z.to_nat (Zlength lv))) as [Hle | Hge].
  - apply sum_odd_at_even_upto_nat_stable with (n := Z.to_nat i) (m := Z.to_nat (Zlength lv)).
    + exact Hle.
    + replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
      exact Hineq.
  - symmetry.
    apply sum_odd_at_even_upto_nat_stable with (n := Z.to_nat (Zlength lv)) (m := Z.to_nat i).
    + exact Hge.
    + replace (Z.of_nat (Z.to_nat (Zlength lv))) with (Zlength lv) by (symmetry; apply Z2Nat.id; lia).
      lia.
Qed.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial.
      rewrite H4.
      unfold sum_odd_at_even_int_range in H5.
      assert (Hrange : INT_MIN <= sum_odd_at_even_upto i lv + Znth (i * 2) lv 0 <= INT_MAX).
      { apply H5 with (i0 := i); [lia|].
        rewrite H3. lia. }
      lia.
    + dump_pre_spatial.
      rewrite H4.
      unfold sum_odd_at_even_int_range in H5.
      assert (Hrange : INT_MIN <= sum_odd_at_even_upto i lv + Znth (i * 2) lv 0 <= INT_MAX).
      { apply H5 with (i0 := i); [lia|].
        rewrite H3. lia. }
      lia.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + lia.
    + lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold sum_odd_at_even_upto.
      rewrite Z2Nat.inj_0.
      reflexivity.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + lia.
    + lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      rewrite H5.
      unfold sum_odd_at_even_upto at 2.
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      rewrite (Nat.add_1_r (Z.to_nat i)).
      unfold sum_odd_at_even_upto_nat at 2.
      lazy iota.
      lazy beta.
      replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
      rewrite H.
      assert (H1eq : Z.eqb 1 1 = true) by reflexivity.
      rewrite H1eq.
      rewrite Z.mul_comm.
      reflexivity.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + lia.
    + lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      rewrite H5.
      unfold sum_odd_at_even_upto at 2.
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      rewrite (Nat.add_1_r (Z.to_nat i)).
      unfold sum_odd_at_even_upto_nat at 2.
      lazy iota.
      lazy beta.
      replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
      destruct (Z.eqb (Z.rem (Znth (2*i) lv 0) 2) 1) eqn:Heqb.
      - apply Z.eqb_eq in Heqb.
        rewrite Z.mul_comm in H.
        rewrite Heqb in H.
        lia.
      - lia.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_121_spec.
    rewrite H3.
    apply sum_odd_at_even_upto_stable; [lia|].
    rewrite H2. lia.
Qed.
