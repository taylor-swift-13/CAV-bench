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
From SimpleC.EE.CAV.proof_20260625_09061721619_p121_solutions Require Import p121_solutions_goal.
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
  assert (Hbound :
    INT_MIN <= sum_odd_at_even_upto i lv + Znth (i * 2) lv 0 <= INT_MAX).
  {
    pose proof (H5 i H6) as Htmp.
    rewrite <- H3 in Htmp.
    assert (Hlt : 2 * i < lst_size_pre) by lia.
    specialize (Htmp Hlt).
    destruct Htmp as [_ Htmp].
    assert (Heq : 2 * i = i * 2) by lia.
    rewrite Heq in Htmp.
    exact Htmp.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite H8.
    exact (proj2 Hbound).
  - dump_pre_spatial.
    rewrite H8.
    exact (proj1 Hbound).
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    rewrite H8.
    unfold sum_odd_at_even_upto at 2.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id by lia; lia).
    replace
      match i with
      | 0 => 0
      | Z.pos y' => Z.pos y'~0
      | Z.neg y' => Z.neg y'~0
      end
    with (i * 2).
    2:{
      destruct i; simpl; lia.
    }
    rewrite H.
    reflexivity.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    rewrite H8.
    unfold sum_odd_at_even_upto at 2.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id by lia; lia).
    replace
      match i with
      | 0 => 0
      | Z.pos y' => Z.pos y'~0
      | Z.neg y' => Z.neg y'~0
      end
    with (i * 2).
    2:{
      destruct i; simpl; lia.
    }
    assert (Z.eqb (Znth (i * 2) lv 0 % 2) 1 = false) as Heqb.
    { apply Z.eqb_neq. exact H. }
    rewrite Heqb.
    reflexivity.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold problem_121_spec.
    rewrite H7.
    unfold sum_odd_at_even_upto.
    assert (Hstabilize :
      forall k,
        sum_odd_at_even_upto_nat (Z.to_nat i + k) lv =
        sum_odd_at_even_upto_nat (Z.to_nat i) lv).
    {
      intro k.
      induction k as [|k IH].
      - rewrite Nat.add_0_r. reflexivity.
      - replace (Z.to_nat i + S k)%nat with (S (Z.to_nat i + k)) by lia.
        simpl.
        rewrite IH.
        replace
          match Z.of_nat (Z.to_nat i + k) with
          | 0 => 0
          | Z.pos y' => Z.pos y'~0
          | Z.neg y' => Z.neg y'~0
          end
        with (2 * Z.of_nat (Z.to_nat i + k)).
        2:{
          destruct (Z.of_nat (Z.to_nat i + k)); reflexivity.
        }
        assert (Znth (2 * Z.of_nat (Z.to_nat i + k)) lv 0 = 0) as Hzero.
        {
          unfold Znth.
          rewrite nth_overflow.
          - reflexivity.
          - apply Nat2Z.inj_le.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            assert (2 * i <= 2 * Z.of_nat (Z.to_nat i + k)) by lia.
            lia.
        }
        rewrite Hzero.
        simpl.
        reflexivity.
    }
    replace (Z.to_nat (Zlength lv)) with
      (Z.to_nat i + (Z.to_nat (Zlength lv) - Z.to_nat i))%nat by lia.
    rewrite Hstabilize.
    reflexivity.
Qed.
