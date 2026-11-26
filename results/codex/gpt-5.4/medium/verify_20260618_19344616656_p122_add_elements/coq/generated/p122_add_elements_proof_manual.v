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
From SimpleC.EE.CAV.verify_20260618_19344616656_p122_add_elements Require Import p122_add_elements_goal.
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
  - pose proof (H8 i H9 H1) as [_ Hbound].
    dump_pre_spatial.
    rewrite H11.
    lia.
  - pose proof (H8 i H9 H1) as [_ Hbound].
    dump_pre_spatial.
    rewrite H11.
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
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H11.
      unfold sum_two_digit_upto.
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
      simpl.
      assert (Hi_nat: Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
      rewrite Hi_nat.
      assert (Hcond: (Z.leb (-99) (Znth i lv 0) && Z.leb (Znth i lv 0) 99)%bool = true).
      {
        apply andb_true_iff.
        split; apply Z.leb_le; lia.
      }
      rewrite Hcond.
      reflexivity.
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
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H10.
      unfold sum_two_digit_upto.
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
      simpl.
      assert (Hi_nat: Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
      rewrite Hi_nat.
      assert (Hcond: (Z.leb (-99) (Znth i lv 0) && Z.leb (Znth i lv 0) 99)%bool = false).
      {
        apply andb_false_iff.
        left.
        apply Z.leb_gt.
        lia.
      }
      rewrite Hcond.
      reflexivity.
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
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H11.
      unfold sum_two_digit_upto.
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
      simpl.
      assert (Hi_nat: Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
      rewrite Hi_nat.
      assert (Hcond: (Z.leb (-99) (Znth i lv 0) && Z.leb (Znth i lv 0) 99)%bool = false).
      {
        apply andb_false_iff.
        right.
        apply Z.leb_gt.
        lia.
      }
      rewrite Hcond.
      reflexivity.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    assert (Hi: i = k_pre) by lia.
    subst i.
    unfold problem_122_spec.
    rewrite H9.
    assert (Hprefix:
      forall n,
        Z.of_nat n <= Zlength lv ->
        sum_two_digit_upto_nat n lv =
        fold_left Z.add
          (filter is_at_most_two_digits (sublist 0 (Z.of_nat n) lv)) 0).
    {
      induction n as [|n IH]; intro Hn.
      - unfold sum_two_digit_upto_nat.
        simpl.
        reflexivity.
      - simpl sum_two_digit_upto_nat.
        rewrite IH by lia.
        rewrite Nat2Z.inj_succ.
        change (Z.succ (Z.of_nat n)) with (Z.of_nat n + 1).
        rewrite (sublist_split 0 (Z.of_nat n + 1) (Z.of_nat n) lv) by lia.
        rewrite (sublist_single 0 (Z.of_nat n) lv) by lia.
        rewrite filter_app.
        rewrite fold_left_app.
        simpl.
        unfold is_at_most_two_digits.
        remember (Znth (Z.of_nat n) lv 0) as x eqn:Hx.
        destruct ((Z.ltb (-100) x && Z.ltb x 100)%bool) eqn:Hltb.
        + assert (Hleb: (Z.leb (-99) x && Z.leb x 99)%bool = true).
          {
            apply andb_true_iff.
            apply andb_true_iff in Hltb as [Hlt1 Hlt2].
            split; apply Z.leb_le;
              [apply Z.ltb_lt in Hlt1 | apply Z.ltb_lt in Hlt2]; lia.
          }
          rewrite Hleb.
          simpl.
          lia.
        + assert (Hleb: (Z.leb (-99) x && Z.leb x 99)%bool = false).
          {
            destruct ((Z.leb (-99) x && Z.leb x 99)%bool) eqn:Hcmp; [|reflexivity].
            apply andb_true_iff in Hcmp as [Hle1 Hle2].
            apply Z.leb_le in Hle1.
            apply Z.leb_le in Hle2.
            apply andb_false_iff in Hltb.
            destruct Hltb as [Hltb | Hltb].
            - apply Z.ltb_ge in Hltb. lia.
            - apply Z.ltb_ge in Hltb. lia.
          }
          rewrite Hleb.
          simpl.
          lia.
    }
    unfold sum_two_digit_upto.
    rewrite Hprefix by lia.
    rewrite Z2Nat.id by lia.
    reflexivity.
Qed.
