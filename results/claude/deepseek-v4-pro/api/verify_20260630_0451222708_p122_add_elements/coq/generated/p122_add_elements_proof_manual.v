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
From SimpleC.EE.CAV.verify_20260630_0451222708_p122_add_elements Require Import p122_add_elements_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p122_add_elements.
Local Open Scope sac.

Local Close Scope sac.
Local Open Scope list_scope.

Lemma sum_two_digit_upto_eq_fold :
  forall (k : Z) (lv : list Z), 0 <= k -> k <= Zlength lv ->
  sum_two_digit_upto k lv =
  fold_left Z.add (filter is_at_most_two_digits (sublist 0 k lv)) 0.
Proof.
  intros k lv Hk Hlen.
  remember (Z.to_nat k) as n eqn:Hn.
  revert k lv Hk Hlen Hn.
  induction n as [|n' IH]; intros k lv Hk Hlen Hn.
  - apply (Z2Nat.inj k 0) in Hn; try lia.
    subst k.
    unfold sum_two_digit_upto.
    rewrite Z2Nat.inj_0.
    simpl.
    reflexivity.
  - assert (0 < k).
    { apply (proj2 (Z2Nat.inj_lt 0 k ltac:(lia) ltac:(lia))).
      rewrite Z2Nat.inj_0, Hn. lia. }
    set (k' := k - 1).
    assert (Hk'_nonneg : 0 <= k') by (subst k'; lia).
    assert (Hk'_len : k' <= Zlength lv) by (subst k'; lia).
    assert (Hk'_nat : Z.to_nat k' = n').
    { subst k'.
      destruct k as [|p|p]; try lia.
      - simpl in Hn. lia.
      - simpl in Hn. simpl.
        rewrite Pos2Nat.inj_sub by lia.
        inversion Hn. reflexivity. }
    unfold sum_two_digit_upto.
    replace k with (k' + 1) by (subst k'; lia).
    assert (Hadd : Z.to_nat (k' + 1) = (Z.to_nat k' + 1)%nat).
    { destruct k' as [|p|p]; simpl; try lia; reflexivity. }
    rewrite Hadd.
    rewrite Hk'_nat.
    replace (n' + 1)%nat with (S n') by lia.
    simpl (sum_two_digit_upto_nat (S n') lv).
    rewrite Z2Nat.id by (subst k'; lia).
    unfold sum_two_digit_upto.
    rewrite (sublist_split 0 (k'+1) k' lv) by lia.
    rewrite sublist_single with (d := 0) by lia.
    rewrite filter_app.
    simpl (filter is_at_most_two_digits (Znth k' lv 0 :: nil)).
    unfold is_at_most_two_digits.
    destruct (Z.ltb (-100) (Znth k' lv 0)) eqn:Hl;
    destruct (Z.ltb (Znth k' lv 0) 100) eqn:Hh.
    + rewrite fold_left_app. simpl.
      rewrite IH with (k := k') (lv := lv) (Hk := Hk'_nonneg) (Hlen := Hk'_len) (Hn := Hk'_nat).
      reflexivity.
    + simpl. rewrite app_nil_r.
      rewrite IH with (k := k') (lv := lv) (Hk := Hk'_nonneg) (Hlen := Hk'_len) (Hn := Hk'_nat).
      reflexivity.
    + simpl. rewrite app_nil_r.
      rewrite IH with (k := k') (lv := lv) (Hk := Hk'_nonneg) (Hlen := Hk'_len) (Hn := Hk'_nat).
      reflexivity.
    + simpl. rewrite app_nil_r.
      rewrite IH with (k := k') (lv := lv) (Hk := Hk'_nonneg) (Hlen := Hk'_len) (Hn := Hk'_nat).
      reflexivity.
Qed.

Local Open Scope sac.

Lemma proof_of_p122_add_elements_safety_wit_6 : p122_add_elements_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold sum_two_digit_int_range in H7.
    pose proof (H7 i H2 H1) as [H7a H7b].
    rewrite <- H6 in H7b.
    lia.
  - dump_pre_spatial.
    unfold sum_two_digit_int_range in H7.
    pose proof (H7 i H2 H1) as [H7a H7b].
    rewrite <- H6 in H7b.
    lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_1 : p122_add_elements_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sum_two_digit_upto.
      unfold sum_two_digit_upto_nat.
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_1 : p122_add_elements_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sum_two_digit_upto.
      replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat.
      2: { destruct i as [|p|p]; simpl; try lia; reflexivity. }
      replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
      simpl (sum_two_digit_upto_nat (S (Z.to_nat i)) lv).
      rewrite Z2Nat.id by lia.
      unfold sum_two_digit_upto.
      rewrite <- H6.
      destruct (Z.ltb (-100) (Znth i lv 0)) eqn:Hl.
      2: { apply Z.ltb_nlt in Hl; lia. }
      destruct (Z.ltb (Znth i lv 0) 100) eqn:Hh.
      2: { apply Z.ltb_nlt in Hh; lia. }
      ring.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sum_two_digit_upto.
      replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat.
      2: { destruct i as [|p|p]; simpl; try lia; reflexivity. }
      replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
      simpl (sum_two_digit_upto_nat (S (Z.to_nat i)) lv).
      rewrite Z2Nat.id by lia.
      unfold sum_two_digit_upto.
      rewrite <- H5.
      destruct (Z.ltb (-100) (Znth i lv 0)) eqn:Hl.
      { apply Z.ltb_lt in Hl; lia. }
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sum_two_digit_upto.
      replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat.
      2: { destruct i as [|p|p]; simpl; try lia; reflexivity. }
      replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
      simpl (sum_two_digit_upto_nat (S (Z.to_nat i)) lv).
      rewrite Z2Nat.id by lia.
      unfold sum_two_digit_upto.
      rewrite <- H6.
      destruct (Z.ltb (-100) (Znth i lv 0)) eqn:Hl.
      2: { reflexivity. }
      destruct (Z.ltb (Znth i lv 0) 100) eqn:Hh.
      { apply Z.ltb_lt in Hh; lia. }
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial.
      assert (Hi : i = k_pre) by lia.
      subst i.
      unfold problem_122_spec.
      rewrite <- H4.
      apply sum_two_digit_upto_eq_fold; try lia.
      rewrite H3. assumption.
Qed.
