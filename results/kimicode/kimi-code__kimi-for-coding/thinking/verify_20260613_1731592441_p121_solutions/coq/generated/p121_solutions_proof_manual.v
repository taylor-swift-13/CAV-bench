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
From SimpleC.EE.CAV.verify_20260613_1731592441_p121_solutions Require Import p121_solutions_goal.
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
  rewrite H3 in H0.
  assert (H2i: 2 * i < Zlength lv) by lia.
  pose proof (H6 i H4 H2i) as [H8 H9].
  rewrite H7.
  destruct H9 as [H9min H9max].
  split_pures.
  - dump_pre_spatial. replace (i * 2) with (2 * i) by lia. exact H9max.
  - dump_pre_spatial. replace (i * 2) with (2 * i) by lia. exact H9min.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  replace (i * 2) with (2 * i) in H by lia.
  assert (Hstep: sum_odd_at_even_upto (i + 1) lv = sum_odd_at_even_upto i lv + Znth (2 * i) lv 0).
  {
    unfold sum_odd_at_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    cbn -[Z.mul Z.add].
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    replace (Z.rem (Znth (2 * i) lv 0) 2) with 1 by (symmetry; exact H).
    reflexivity.
  }
  repeat rewrite <- logic_equiv_andp_assoc.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. replace (i * 2) with (2 * i) by lia. rewrite H7. rewrite Hstep. reflexivity.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  replace (i * 2) with (2 * i) in H by lia.
  assert (Hstep: sum_odd_at_even_upto (i + 1) lv = sum_odd_at_even_upto i lv).
  {
    unfold sum_odd_at_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    cbn -[Z.mul Z.add].
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (Z.eqb (Z.rem (Znth (2 * i) lv 0) 2) 1) eqn:Heq.
    - exfalso. apply H. rewrite Z.eqb_eq in Heq. exact Heq.
    - reflexivity.
  }
  repeat rewrite <- logic_equiv_andp_assoc.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. rewrite H7. rewrite Hstep. reflexivity.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  replace (i * 2) with (2 * i) in H by lia.
  rewrite H2 in H.
  assert (Hhelper: forall (n : nat) (l : list Z),
    2 * Z.of_nat n >= Zlength l ->
    forall (m : nat), (n <= m)%nat ->
    sum_odd_at_even_upto_nat n l = sum_odd_at_even_upto_nat m l).
  {
    intros n l Hn m Hnm.
    induction Hnm as [| m Hnm IH].
    - reflexivity.
    - rewrite IH.
      assert (Hstep: sum_odd_at_even_upto_nat m l = sum_odd_at_even_upto_nat (S m) l).
      {
        unfold sum_odd_at_even_upto_nat; fold sum_odd_at_even_upto_nat.
        assert (Hovf: Znth (2 * Z.of_nat m) l 0 = 0).
        {
          unfold Znth.
          replace (Z.to_nat (2 * Z.of_nat m)) with (2 * m)%nat by lia.
          assert (Hlen: (length l <= 2 * m)%nat).
          {
            rewrite Zlength_correct in Hn.
            assert (Hle: Z.of_nat (length l) <= 2 * Z.of_nat m) by lia.
            replace (2 * Z.of_nat m) with (Z.of_nat (2 * m)) in Hle by lia.
            apply Nat2Z.inj_le in Hle.
            lia.
          }
          apply nth_overflow.
          exact Hlen.
        }
        rewrite Hovf.
        reflexivity.
      }
      rewrite Hstep.
      reflexivity.
  }
  assert (Hi_len: (Z.to_nat i <= Z.to_nat (Zlength lv))%nat) by lia.
  assert (Hconvert: 2 * i = 2 * Z.of_nat (Z.to_nat i)) by lia.
  rewrite Hconvert in H.
  pose proof (Hhelper (Z.to_nat i) lv H (Z.to_nat (Zlength lv)) Hi_len) as Heq.
  unfold sum_odd_at_even_upto in H6, Heq.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_121_spec.
    rewrite H6.
    rewrite Heq.
    reflexivity.
Qed.
