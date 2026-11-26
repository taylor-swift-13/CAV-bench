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
From SimpleC.EE.CAV.verify_20260615_1753594563_p122_add_elements Require Import p122_add_elements_goal.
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
  assert (Hr := H8 i H9 H1).
  destruct Hr as [_ Hr].
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_1 : p122_add_elements_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_1 : p122_add_elements_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst s.
      unfold sum_two_digit_upto.
      replace (sum_two_digit_upto_nat (Z.to_nat (i + 1)) lv)
        with (sum_two_digit_upto_nat (S (Z.to_nat i)) lv).
      2:{
        rewrite Z2Nat.inj_add by lia.
        change (Pos.to_nat 1) with 1%nat.
        f_equal.
        lia.
      }
      simpl.
      rewrite Z2Nat.id by lia.
      assert (Hb1 : (-99 <=? Znth i lv 0) = true).
      { apply Z.leb_le. lia. }
      assert (Hb2 : (Znth i lv 0 <=? 99) = true).
      { apply Z.leb_le. lia. }
      rewrite Hb1, Hb2.
      reflexivity.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst s.
      unfold sum_two_digit_upto.
      replace (sum_two_digit_upto_nat (Z.to_nat (i + 1)) lv)
        with (sum_two_digit_upto_nat (S (Z.to_nat i)) lv).
      2:{
        rewrite Z2Nat.inj_add by lia.
        change (Pos.to_nat 1) with 1%nat.
        f_equal.
        lia.
      }
      simpl.
      rewrite Z2Nat.id by lia.
      assert (Hb : (-99 <=? Znth i lv 0) = false).
      { apply Z.leb_gt. lia. }
      rewrite Hb.
      reflexivity.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst s.
      unfold sum_two_digit_upto.
      replace (sum_two_digit_upto_nat (Z.to_nat (i + 1)) lv)
        with (sum_two_digit_upto_nat (S (Z.to_nat i)) lv).
      2:{
        rewrite Z2Nat.inj_add by lia.
        change (Pos.to_nat 1) with 1%nat.
        f_equal.
        lia.
      }
      simpl.
      rewrite Z2Nat.id by lia.
      assert (Hb1 : (-99 <=? Znth i lv 0) = true).
      { apply Z.leb_le. lia. }
      assert (Hb2 : (Znth i lv 0 <=? 99) = false).
      { apply Z.leb_gt. lia. }
      rewrite Hb1, Hb2.
      reflexivity.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    assert (Hi : i = k_pre) by lia.
    subst i s.
    unfold problem_122_spec, sum_two_digit_upto.
    assert (Hklen_nat : (Z.to_nat k_pre <= length lv)%nat).
    {
      rewrite Zlength_correct in H4.
      apply Nat2Z.inj_le.
      rewrite Z2Nat.id by lia.
      lia.
    }
    assert (Hsum_nat :
      forall n l,
        (n <= length l)%nat ->
        sum_two_digit_upto_nat n l =
        fold_left Z.add (filter is_at_most_two_digits (firstn n l)) 0).
    {
      intros n.
      induction n as [| n IH]; intros l Hlen.
      - reflexivity.
      - assert (Hlen' : (n <= length l)%nat) by lia.
        specialize (IH l Hlen').
        assert (Htail_nonempty : skipn n l <> nil).
        {
          intro Hnil.
          pose proof (f_equal (@length Z) Hnil) as Hlen_nil.
          rewrite length_skipn in Hlen_nil.
          simpl in Hlen_nil.
          lia.
        }
        destruct (skipn n l) as [| a tail] eqn:Hskip; [contradiction|].
        assert (Hnth : nth n l 0 = a).
        {
          replace n with (n + 0)%nat by lia.
          rewrite <- (nth_skipn n l 0 0).
          rewrite Hskip.
          simpl.
          reflexivity.
        }
        assert (Hfirst : firstn (S n) l = firstn n l ++ (a :: nil)).
        {
          rewrite <- (firstn_skipn n l) at 1.
          rewrite Hskip.
          replace (S n) with (length (firstn n l) + 1)%nat.
          2:{
            rewrite firstn_length_le by lia.
            lia.
          }
          rewrite firstn_app_2.
          simpl.
          reflexivity.
        }
        rewrite Hfirst.
        rewrite filter_app.
        rewrite fold_left_app.
        simpl.
        rewrite <- IH.
        unfold Znth.
        rewrite Nat2Z.id.
        rewrite Hnth.
        assert (Hdigits :
          is_at_most_two_digits a =
          ((-99 <=? a) && (a <=? 99))%bool).
        {
          unfold is_at_most_two_digits.
          destruct ((-100 <? a) && (a <? 100))%bool eqn:Hl;
          destruct ((-99 <=? a) && (a <=? 99))%bool eqn:Hr; try reflexivity.
          - apply andb_true_iff in Hl.
            apply andb_false_iff in Hr.
            destruct Hl as [Hl1 Hl2].
            destruct Hr as [Hr1 | Hr2].
            + apply Z.ltb_lt in Hl1.
              apply Z.ltb_lt in Hl2.
              apply Z.leb_gt in Hr1.
              lia.
            + apply Z.ltb_lt in Hl1.
              apply Z.ltb_lt in Hl2.
              apply Z.leb_gt in Hr2.
              lia.
          - apply andb_false_iff in Hl.
            apply andb_true_iff in Hr.
            destruct Hr as [Hr1 Hr2].
            destruct Hl as [Hl1 | Hl2].
            + apply Z.ltb_ge in Hl1.
              apply Z.leb_le in Hr1.
              lia.
            + apply Z.ltb_ge in Hl2.
              apply Z.leb_le in Hr2.
              lia.
        }
        rewrite Hdigits.
        destruct ((-99 <=? a) && (a <=? 99))%bool; reflexivity.
    }
    change (sublist 0 k_pre lv) with (firstn (Z.to_nat k_pre) lv).
    rewrite <- Hsum_nat by exact Hklen_nat.
    reflexivity.
Qed.
