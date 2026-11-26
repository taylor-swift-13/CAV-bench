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
From SimpleC.EE.CAV.verify_20260625_2153428824_p121_solutions Require Import p121_solutions_goal.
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
    assert (Hge : 2 * i < Zlength lv) by lia.
    specialize (H5 i H6 Hge).
    destruct H5 as [H5a H5b].
    rewrite <- H8 in H5b.
    replace (i * 2) with (2 * i) in * by lia.
    lia.
  - dump_pre_spatial.
    assert (Hge : 2 * i < Zlength lv) by lia.
    specialize (H5 i H6 Hge).
    destruct H5 as [H5a H5b].
    rewrite <- H8 in H5b.
    replace (i * 2) with (2 * i) in * by lia.
    lia.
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
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep : sum_odd_at_even_upto (i + 1) lv =
        (if Z.eqb (Z.rem (Znth (2 * i) lv 0) 2) 1
         then sum_odd_at_even_upto i lv + Znth (2 * i) lv 0
         else sum_odd_at_even_upto i lv)).
      { unfold sum_odd_at_even_upto.
        assert (Htoi : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
        rewrite Htoi.
        simpl.
        assert (Hzid : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; exact H6).
        rewrite Hzid.
        reflexivity. }
      rewrite Hstep.
      rewrite <- H8.
      replace (2 * i) with (i * 2) in * by lia.
      destruct (Z.eqb (Z.rem (Znth (i * 2) lv 0) 2) 1) eqn:Heqb.
      * reflexivity.
      * apply Z.eqb_neq in Heqb. exfalso. apply Heqb. exact H.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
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
      assert (Hstep : sum_odd_at_even_upto (i + 1) lv =
        (if Z.eqb (Z.rem (Znth (2 * i) lv 0) 2) 1
         then sum_odd_at_even_upto i lv + Znth (2 * i) lv 0
         else sum_odd_at_even_upto i lv)).
      { unfold sum_odd_at_even_upto.
        assert (Htoi : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
        rewrite Htoi.
        simpl.
        assert (Hzid : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; exact H6).
        rewrite Hzid.
        reflexivity. }
      rewrite Hstep.
      rewrite <- H8.
      replace (2 * i) with (i * 2) in * by lia.
      destruct (Z.eqb (Z.rem (Znth (i * 2) lv 0) 2) 1) eqn:Heqb.
      * apply Z.eqb_eq in Heqb. exfalso. apply H. exact Heqb.
      * reflexivity.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_121_spec.
    unfold sum_odd_at_even_upto.
    assert (Hlen_nat : Z.to_nat (Zlength lv) = length lv).
    { rewrite Zlength_correct. lia. }
    rewrite Hlen_nat.
    unfold sum_odd_at_even_upto in H7.
    assert (Hext : forall (m nA : nat) (l : list Z),
      (m <= nA)%nat ->
      (forall k : nat, (m <= k < nA)%nat -> (length l <= (2 * k)%nat)%nat) ->
      sum_odd_at_even_upto_nat nA l = sum_odd_at_even_upto_nat m l).
    {
      intros m nA l HmnA Hall.
      induction nA.
      - assert (m = 0%nat) by lia. subst. reflexivity.
      - destruct (Nat.eq_dec m (S nA)) as [Heq | Hneq].
        + subst. reflexivity.
        + assert (HmnA' : (m <= nA)%nat) by lia.
          assert (HnA_ge : (length l <= (2 * nA)%nat)%nat) by (apply (Hall nA); lia).
          change (sum_odd_at_even_upto_nat (S nA) l) with
            (let s := sum_odd_at_even_upto_nat nA l in
             let i := Z.of_nat nA in
             let x := Znth (2 * i) l 0 in
             if Z.eqb (Z.rem x 2) 1 then s + x else s).
          unfold Znth.
          assert (Hconv : Z.to_nat (2 * Z.of_nat nA) = (2 * nA)%nat).
          { revert HnA_ge Hall HmnA HmnA' Hneq. lia. }
          rewrite Hconv.
          assert (Hnth0 : nth (2 * nA) l 0 = 0).
          { apply nth_overflow. exact HnA_ge. }
          rewrite Hnth0.
          simpl.
          apply IHnA. exact HmnA'. intros k' Hk'. apply Hall. lia.
    }
    assert (H2ge : (2 * Z.to_nat i >= length lv)%nat) by lia.
    destruct (Z.leb i (Zlength lv)) eqn:Hleb.
    + apply Z.leb_le in Hleb.
      rewrite (Hext (Z.to_nat i) (length lv) lv).
      * rewrite <- H7. reflexivity.
      * lia.
      * intros k Hk.
        assert (2 * Z.to_nat i >= length lv)%nat by exact H2ge.
        lia.
    + apply Z.leb_gt in Hleb.
      rewrite H7.
      rewrite (Hext (length lv) (Z.to_nat i) lv).
      * reflexivity.
      * lia.
      * intros k Hk. lia.
Qed.

