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
From SimpleC.EE.CAV.proof_20260625_1553129849_p122_add_elements Require Import p122_add_elements_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p122_add_elements.
Local Open Scope sac.

Lemma proof_of_p122_add_elements_safety_wit_6 : p122_add_elements_safety_wit_6.
Proof.
  pre_process.
  pose proof (H8 i ltac:(lia) ltac:(lia)) as Hrange.
  destruct Hrange as [_ Hrange].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_1 : p122_add_elements_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_1 : p122_add_elements_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + subst s.
      unfold sum_two_digit_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by (rewrite Z2Nat.inj_add; lia).
      rewrite Hnat.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
      assert (andb (Z.leb (-99) (Znth i lv 0)) (Z.leb (Znth i lv 0) 99) = true) as Hcond.
      {
        apply andb_true_intro.
        split; apply Z.leb_le; lia.
      }
      rewrite Hcond.
      dump_pre_spatial.
      reflexivity.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + subst s.
      unfold sum_two_digit_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by (rewrite Z2Nat.inj_add; lia).
      rewrite Hnat.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
      assert (andb (Z.leb (-99) (Znth i lv 0)) (Z.leb (Znth i lv 0) 99) = false) as Hcond.
      {
        replace (Z.leb (-99) (Znth i lv 0)) with false.
        - reflexivity.
        - symmetry. apply Z.leb_gt. lia.
      }
      rewrite Hcond.
      dump_pre_spatial.
      reflexivity.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + subst s.
      unfold sum_two_digit_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by (rewrite Z2Nat.inj_add; lia).
      rewrite Hnat.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
      assert (andb (Z.leb (-99) (Znth i lv 0)) (Z.leb (Znth i lv 0) 99) = false) as Hcond.
      {
        replace (Z.leb (Znth i lv 0) 99) with false.
        - destruct (Z.leb (-99) (Znth i lv 0)); reflexivity.
        - symmetry. apply Z.leb_gt. lia.
      }
      rewrite Hcond.
      dump_pre_spatial.
      reflexivity.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - subst s.
    assert (Hi : i = k_pre) by lia.
    subst i.
    unfold problem_122_spec.
    unfold sum_two_digit_upto.
    assert (Hk_nonneg : 0 <= k_pre) by lia.
    assert (Hk_nat : Z.of_nat (Z.to_nat k_pre) = k_pre) by (apply Z2Nat.id; lia).
    assert (Hsum :
      forall (n : nat) (l : list Z),
        (n <= length l)%nat ->
        sum_two_digit_upto_nat n l =
        fold_left Z.add (filter is_at_most_two_digits (firstn n l)) 0).
    {
      induction n as [|n IH]; intros l Hle.
      - reflexivity.
      - simpl sum_two_digit_upto_nat.
        assert (Hle_n : (n <= length l)%nat) by lia.
        assert (Hlt_n : (n < length l)%nat) by lia.
        rewrite (IH l Hle_n).
        assert (Hfirstn : firstn (S n) l = firstn n l ++ cons (nth n l 0) nil).
        {
          rewrite (firstn_skipSn 0 n l) at 1; try lia.
          rewrite firstn_app.
          assert (Hlen_firstn : length (firstn n l) = n).
          { rewrite firstn_length_le; lia. }
          rewrite Hlen_firstn.
          rewrite firstn_all2 by lia.
          replace (S n - n)%nat with 1%nat by lia.
          simpl.
          reflexivity.
        }
        rewrite Hfirstn.
        rewrite filter_app.
        simpl.
        rewrite fold_left_app.
        simpl.
        unfold Znth.
        rewrite Nat2Z.id.
        assert (Hpred_eq :
          is_at_most_two_digits (nth n l 0) =
          ((-99 <=? nth n l 0) && (nth n l 0 <=? 99))%bool).
        {
          unfold is_at_most_two_digits.
          destruct (Z.ltb_spec (-100) (nth n l 0));
          destruct (Z.ltb_spec (nth n l 0) 100);
          simpl; rewrite ?Z.leb_le, ?Z.leb_gt; try lia; reflexivity.
        }
        rewrite Hpred_eq.
        destruct (((-99 <=? nth n l 0) && (nth n l 0 <=? 99))%bool); reflexivity.
    }
    assert (Hlen_nat : (Z.to_nat k_pre <= length lv)%nat).
    {
      apply Nat2Z.inj_le.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      lia.
    }
    rewrite Hsum with (l := lv) by exact Hlen_nat.
    unfold sublist.
    simpl.
    dump_pre_spatial.
    reflexivity.
Qed.
