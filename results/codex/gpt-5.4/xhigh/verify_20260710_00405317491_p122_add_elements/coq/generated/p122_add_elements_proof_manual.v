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
From SimpleC.EE.CAV.verify_20260710_00405317491_p122_add_elements Require Import p122_add_elements_goal.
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
  split_pures.
  - dump_pre_spatial.
    rewrite H10.
    pose proof (H5 i H6 H7) as [_ Hsum_range].
    lia.
  - dump_pre_spatial.
    rewrite H10.
    pose proof (H5 i H6 H7) as [_ Hsum_range].
    lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_1 : p122_add_elements_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_3 : p122_add_elements_entail_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_4_1 : p122_add_elements_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - repeat split_pures; try (dump_pre_spatial; try assumption; lia).
    dump_pre_spatial.
    rewrite H10.
    unfold sum_two_digit_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    destruct (Z.leb (-99) (Znth i lv 0)) eqn:Hlo;
    destruct (Z.leb (Znth i lv 0) 99) eqn:Hhi; simpl.
    + reflexivity.
    + apply Z.leb_gt in Hhi. lia.
    + apply Z.leb_gt in Hlo. lia.
    + apply Z.leb_gt in Hlo. lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_4_2 : p122_add_elements_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - repeat split_pures; try (dump_pre_spatial; try assumption; lia).
    dump_pre_spatial.
    rewrite H9.
    unfold sum_two_digit_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    destruct (Z.leb (-99) (Znth i lv 0)) eqn:Hlo;
    destruct (Z.leb (Znth i lv 0) 99) eqn:Hhi; simpl.
    + apply Z.leb_le in Hlo. lia.
    + apply Z.leb_le in Hlo. lia.
    + reflexivity.
    + reflexivity.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_4_3 : p122_add_elements_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - repeat split_pures; try (dump_pre_spatial; try assumption; lia).
    dump_pre_spatial.
    rewrite H10.
    unfold sum_two_digit_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    destruct (Z.leb (-99) (Znth i lv 0)) eqn:Hlo;
    destruct (Z.leb (Znth i lv 0) 99) eqn:Hhi; simpl.
    + apply Z.leb_le in Hhi. lia.
    + reflexivity.
    + apply Z.leb_gt in Hlo. lia.
    + apply Z.leb_gt in Hlo. lia.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    assert (Hi : i = k_pre) by lia.
    subst i.
    unfold problem_122_spec.
    rewrite H9.
    assert (
      Hsum_prefix :
        forall prefix suffix,
          sum_two_digit_upto_nat (length prefix) (prefix ++ suffix) =
          fold_left Z.add (filter is_at_most_two_digits prefix) 0).
    {
      intros prefix.
      induction prefix using rev_ind; intros suffix.
      - simpl. reflexivity.
      - rewrite length_app. simpl.
        rewrite Nat.add_1_r.
        rewrite <- app_assoc. simpl.
        rewrite app_Znth2 by (rewrite Zlength_correct; lia).
        rewrite Zlength_correct.
        rewrite Z.sub_diag. simpl.
        rewrite IHprefix.
        rewrite filter_app, fold_left_app. simpl.
        rewrite Znth0_cons.
        assert (
          Hdigit :
            ((-99 <=? x) && (x <=? 99))%bool = is_at_most_two_digits x).
        {
          unfold is_at_most_two_digits.
          destruct (Z.leb (-99) x) eqn:Hlo;
          destruct (Z.leb x 99) eqn:Hhi;
          destruct (Z.ltb (-100) x) eqn:Hlo';
          destruct (Z.ltb x 100) eqn:Hhi';
          simpl; try reflexivity;
          try (apply Z.leb_le in Hlo);
          try (apply Z.leb_gt in Hlo);
          try (apply Z.leb_le in Hhi);
          try (apply Z.leb_gt in Hhi);
          try (apply Z.ltb_lt in Hlo');
          try (apply Z.ltb_ge in Hlo');
          try (apply Z.ltb_lt in Hhi');
          try (apply Z.ltb_ge in Hhi');
          lia.
        }
        rewrite Hdigit.
        destruct (is_at_most_two_digits x); reflexivity.
    }
    assert (Hdecomp : lv = sublist 0 k_pre lv ++ sublist k_pre (Zlength lv) lv).
    {
      transitivity (sublist 0 (Zlength lv) lv).
      - symmetry. apply sublist_self. reflexivity.
      - apply sublist_split; lia.
    }
    assert (Hlen : length (sublist 0 k_pre lv) = Z.to_nat k_pre).
    { rewrite sublist_length; lia. }
    assert (HZlen : Zlength (sublist 0 k_pre lv) = k_pre).
    { apply Zlength_sublist0; lia. }
    unfold sum_two_digit_upto.
    rewrite Hdecomp.
    rewrite <- Hlen.
    rewrite (Hsum_prefix
      (sublist 0 k_pre lv)
      (sublist k_pre (Zlength lv) lv)).
    rewrite <- HZlen at 2.
    rewrite sublist_app_exact1.
    reflexivity.
Qed.
