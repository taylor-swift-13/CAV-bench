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
From SimpleC.EE.CAV.verify_20260621_08173020079_p121_solutions Require Import p121_solutions_goal.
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
  assert (Hrange_i :
    INT_MIN <= sum_odd_at_even_upto i lv + Znth (2 * i) lv 0 <= INT_MAX).
  {
    assert (Hlt_range : 2 * i < Zlength lv) by (rewrite <- H3; lia).
    destruct (H5 i H6 Hlt_range) as [_ Hsum].
    exact Hsum.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite H8.
    replace (i * 2) with (2 * i) by lia.
    lia.
  - dump_pre_spatial.
    rewrite H8.
    replace (i * 2) with (2 * i) by lia.
    lia.
Qed. 

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hstep :
    sum_odd_at_even_upto (i + 1) lv =
    sum_odd_at_even_upto i lv + Znth (i * 2) lv 0).
  {
    unfold sum_odd_at_even_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite (Z2Nat.inj_succ i) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    destruct i; simpl in *; try lia.
    - rewrite H. simpl. reflexivity.
    - replace (Z.pos p~0) with (Z.pos (p * 2)) by lia.
      rewrite H. simpl. reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Hstep.
      rewrite H8.
      reflexivity.
Qed. 

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hstep :
    sum_odd_at_even_upto (i + 1) lv =
    sum_odd_at_even_upto i lv).
  {
    unfold sum_odd_at_even_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite (Z2Nat.inj_succ i) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    destruct i; simpl in *; try lia.
    - destruct (Z.eqb (Z.rem (Znth 0 lv 0) 2) 1) eqn:Heq.
      + apply Z.eqb_eq in Heq. contradiction.
      + reflexivity.
    - replace (Z.pos p~0) with (Z.pos (p * 2)) by lia.
      destruct (Z.eqb (Z.rem (Znth (Z.pos (p * 2)) lv 0) 2) 1) eqn:Heq.
      + apply Z.eqb_eq in Heq. contradiction.
      + reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Hstep.
      exact H8.
Qed. 

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  subst s.
  assert (Htail :
    forall n,
      (Z.to_nat i <= n)%nat ->
      sum_odd_at_even_upto_nat n lv =
      sum_odd_at_even_upto_nat (Z.to_nat i) lv).
  {
    induction n as [| n IH]; intros Hle.
    - assert (Hztoi : Z.to_nat i = 0%nat) by lia.
      rewrite Hztoi.
      reflexivity.
    - destruct (Nat.eq_dec (Z.to_nat i) (S n)) as [Heq | Hneq].
      + rewrite Heq.
        reflexivity.
      + assert (Z.to_nat i <= n)%nat by lia.
        simpl.
        rewrite IH by lia.
        assert (Hnth : Znth (2 * Z.of_nat n) lv 0 = 0).
        {
          unfold Znth.
          rewrite nth_overflow.
          - reflexivity.
          - apply Nat2Z.inj_le.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            assert (i <= Z.of_nat n) by lia.
            lia.
        }
        replace match Z.of_nat n with
                | 0 => 0
                | Z.pos y' => Z.pos y'~0
                | Z.neg y' => Z.neg y'~0
                end with (2 * Z.of_nat n) by (destruct n; simpl; lia).
        rewrite Hnth.
        simpl.
        reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_121_spec.
    unfold sum_odd_at_even_upto.
    assert (Hle_len : (Z.to_nat i <= Z.to_nat (Zlength lv))%nat).
    { apply Z2Nat.inj_le; lia. }
    rewrite (Htail (Z.to_nat (Zlength lv)) Hle_len).
    reflexivity.
Qed. 
