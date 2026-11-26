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
From SimpleC.EE.CAV.verify_20260625_22305010790_p122_add_elements Require Import p122_add_elements_goal.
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
    pose proof (H11 i H8 H1) as [Hr1 Hr2].
    lia.
  - dump_pre_spatial.
    pose proof (H11 i H8 H1) as [Hr1 Hr2].
    lia.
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
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H10.
      unfold sum_two_digit_upto.
      assert (Hsucc : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { replace (i + 1) with (Z.succ i) by lia.
        apply Z2Nat.inj_succ. lia. }
      rewrite Hsucc.
      simpl.
      rewrite Z2Nat.id by lia.
      assert (Hcond : (Z.leb (-99) (Znth i lv 0) && Z.leb (Znth i lv 0) 99)%bool = true).
      { rewrite Bool.andb_true_iff. split.
        - apply Z.leb_le. lia.
        - apply Z.leb_le. lia. }
      rewrite Hcond.
      reflexivity.
    + dump_pre_spatial. exact H11.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H9.
      unfold sum_two_digit_upto.
      assert (Hsucc : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { replace (i + 1) with (Z.succ i) by lia.
        apply Z2Nat.inj_succ. lia. }
      rewrite Hsucc.
      simpl.
      rewrite Z2Nat.id by lia.
      assert (Hcond : (Z.leb (-99) (Znth i lv 0) && Z.leb (Znth i lv 0) 99)%bool = false).
      { rewrite Bool.andb_false_iff. left. apply Z.leb_gt. exact H. }
      rewrite Hcond.
      reflexivity.
    + dump_pre_spatial. exact H10.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H10.
      unfold sum_two_digit_upto.
      assert (Hsucc : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { replace (i + 1) with (Z.succ i) by lia.
        apply Z2Nat.inj_succ. lia. }
      rewrite Hsucc.
      simpl.
      rewrite Z2Nat.id by lia.
      assert (Hcond : (Z.leb (-99) (Znth i lv 0) && Z.leb (Znth i lv 0) 99)%bool = false).
      { rewrite Bool.andb_false_iff. right. apply Z.leb_gt. lia. }
      rewrite Hcond.
      reflexivity.
    + dump_pre_spatial. exact H11.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    assert (Hi : i = k_pre) by lia.
    subst i.
    unfold problem_122_spec.
    rewrite H8.
    unfold sum_two_digit_upto.
    assert (Hequiv : forall x, is_at_most_two_digits x = (Z.leb (-99) x && Z.leb x 99)%bool).
    { intro x. unfold is_at_most_two_digits.
      assert (He1 : Z.ltb (-100) x = Z.leb (-99) x).
      { destruct (Z.leb (-99) x) eqn:E.
        - apply Z.leb_le in E. apply Z.ltb_lt. lia.
        - apply Z.leb_gt in E. apply Z.ltb_ge. lia. }
      assert (He2 : Z.ltb x 100 = Z.leb x 99).
      { destruct (Z.leb x 99) eqn:E.
        - apply Z.leb_le in E. apply Z.ltb_lt. lia.
        - apply Z.leb_gt in E. apply Z.ltb_ge. lia. }
      rewrite He1, He2. reflexivity. }
    assert (Hlem : forall m (l: list Z),
      Z.of_nat m <= Zlength l ->
      sum_two_digit_upto_nat m l = fold_left Z.add (filter is_at_most_two_digits (sublist 0 (Z.of_nat m) l)) 0).
    { induction m; intros l Hlen.
      - simpl. unfold sublist. simpl. reflexivity.
      - cbn [sum_two_digit_upto_nat].
        rewrite Nat2Z.inj_succ.
        replace (Z.succ (Z.of_nat m)) with (Z.of_nat m + 1) by lia.
        rewrite (sublist_split 0 (Z.of_nat m + 1) (Z.of_nat m) l) by (split; lia).
        rewrite (sublist_single 0 (Z.of_nat m) l) by lia.
        rewrite filter_app, fold_left_app.
        rewrite (IHm l ltac:(lia)).
        cbn [filter].
        rewrite Hequiv.
        destruct (Z.leb (-99) (Znth (Z.of_nat m) l 0) && Z.leb (Znth (Z.of_nat m) l 0) 99)%bool eqn:E.
        + cbn [fold_left]. lia.
        + cbn [fold_left]. lia. }
    assert (Hk : Z.of_nat (Z.to_nat k_pre) = k_pre) by (apply Z2Nat.id; lia).
    rewrite <- Hk at 2.
    apply (Hlem (Z.to_nat k_pre) lv).
    rewrite Hk. rewrite <- H4. exact H3.
Qed.
