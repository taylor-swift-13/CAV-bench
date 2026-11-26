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
From SimpleC.EE.CAV.verify_20260628_16401430751_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p121_solutions.
Local Open Scope sac.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (2 * i < Zlength lv) as Hlt by lia.
    specialize (H5 i H6 Hlt).
    rewrite H10.
    destruct H5 as [_ Hsum_add].
    replace (i * 2) with (2 * i) by lia.
    lia.
  - dump_pre_spatial.
    assert (2 * i < Zlength lv) as Hlt by lia.
    specialize (H5 i H6 Hlt).
    rewrite H10.
    destruct H5 as [_ Hsum_add].
    replace (i * 2) with (2 * i) by lia.
    lia.
Qed. 

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p121_solutions_entail_wit_2 : p121_solutions_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
  unfold problem_121_spec.
  rewrite H9.
  unfold sum_odd_at_even_upto.
  assert (HZnth0 : forall k,
             i <= k ->
             Znth (2 * k) lv 0 = 0).
  {
    intros k Hk.
    unfold Znth.
    apply nth_overflow.
    apply Nat2Z.inj_le.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hstable :
            forall n,
              (Z.to_nat i <= n)%nat ->
              sum_odd_at_even_upto_nat n lv =
              sum_odd_at_even_upto_nat (Z.to_nat i) lv).
  {
    induction n as [| n IH]; intros Hle.
    - assert (Z.to_nat i = 0%nat) as Hi0 by lia.
      rewrite Hi0.
      reflexivity.
    - destruct (Nat.eq_dec (Z.to_nat i) (S n)).
      + rewrite e.
        reflexivity.
      + assert (Z.to_nat i <= n)%nat as Hle_n by lia.
        change (sum_odd_at_even_upto_nat (S n) lv)
          with (let s0 := sum_odd_at_even_upto_nat n lv in
                let j := Z.of_nat n in
                let x := Znth (2 * j) lv 0 in
                if Z.eqb (Z.rem x 2) 1 then s0 + x else s0).
        rewrite IH by exact Hle_n.
        assert (i <= Z.of_nat n) as Hi_n.
        {
          apply Nat2Z.inj_le in Hle_n.
          rewrite Z2Nat.id in Hle_n by lia.
          lia.
        }
        cbn zeta.
        rewrite HZnth0 by exact Hi_n.
        simpl.
        lia.
  }
  symmetry.
  apply Hstable.
  apply Z2Nat.inj_le; lia.
Qed. 

Lemma proof_of_p121_solutions_entail_wit_3_1 : p121_solutions_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
  unfold sum_odd_at_even_upto.
  rewrite H10.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  replace (2 * i) with (i * 2) by lia.
  replace (match i with
           | Z0 => Z0
           | Zpos y' => Zpos (xO y')
           | Zneg y' => Zneg (xO y')
           end) with (2 * i) by (destruct i; reflexivity).
  replace (2 * i) with (i * 2) by lia.
  rewrite H.
  simpl.
  unfold sum_odd_at_even_upto.
  lia.
Qed. 

Lemma proof_of_p121_solutions_entail_wit_3_2 : p121_solutions_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
  unfold sum_odd_at_even_upto.
  rewrite H10.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  replace (2 * i) with (i * 2) by lia.
  replace (match i with
           | Z0 => Z0
           | Zpos y' => Zpos (xO y')
           | Zneg y' => Zneg (xO y')
           end) with (2 * i) by (destruct i; reflexivity).
  replace (2 * i) with (i * 2) by lia.
  destruct (Z.eqb_spec (Z.rem (Znth (i * 2) lv 0) 2) 1) as [Heq | Hneq].
  + exfalso.
    apply H.
    exact Heq.
  + unfold sum_odd_at_even_upto.
    lia.
Qed. 
