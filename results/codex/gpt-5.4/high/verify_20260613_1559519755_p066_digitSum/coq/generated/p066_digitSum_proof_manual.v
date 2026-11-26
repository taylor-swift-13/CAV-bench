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
From SimpleC.EE.CAV.verify_20260613_1559519755_p066_digitSum Require Import p066_digitSum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p066_digitSum.
Local Open Scope sac.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    match goal with
    | Hrange : digit_sum_int_range l, Hsum : sum = sum_upper_upto i l |- _ =>
        unfold digit_sum_int_range in Hrange;
        rewrite Hsum;
        specialize (Hrange i);
        assert (Hi0 : 0 <= i) by lia;
        assert (Hilen : i < Zlength l) by lia;
        specialize (Hrange Hi0 Hilen);
        destruct Hrange as [_ Hrange];
        lia
    end.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    match goal with
    | Hrange : digit_sum_int_range l, Hsum : sum = sum_upper_upto i l |- _ =>
        unfold digit_sum_int_range in Hrange;
        rewrite Hsum;
        specialize (Hrange i);
        assert (Hi0 : 0 <= i) by lia;
        assert (Hilen : i < Zlength l) by lia;
        specialize (Hrange Hi0 Hilen);
        destruct Hrange as [_ Hrange];
        lia
    end.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - match goal with
    | Hret : retval = len |- _ => subst retval
    end.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n"))) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      unfold sum_upper_upto.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    rewrite H10.
    assert (HiZnth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    {
      rewrite app_Znth1 by lia.
      reflexivity.
    }
    rewrite HiZnth in H, H0 |- *.
    unfold sum_upper_upto.
    change (sum_upper_list (firstn (Z.to_nat (i + 1)) l))
      with (sum_upper_list (sublist 0 (i + 1) l)).
    change (sum_upper_list (firstn (Z.to_nat i) l))
      with (sum_upper_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    assert (Happ : forall l1 l2, sum_upper_list (l1 ++ l2) = sum_upper_list l1 + sum_upper_list l2).
    {
      intros l1 l2.
      induction l1 as [|x xs IH]; simpl; lia.
    }
    rewrite Happ.
    simpl.
    assert (Hupper : is_upper (Znth i l 0) = true).
    {
      unfold is_upper.
      apply andb_true_intro.
      split.
      - apply Z.leb_le. lia.
      - apply Z.leb_le. lia.
    }
    rewrite Hupper.
    lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    rewrite H9.
    assert (HiZnth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    {
      rewrite app_Znth1 by lia.
      reflexivity.
    }
    rewrite HiZnth in H.
    unfold sum_upper_upto.
    change (sum_upper_list (firstn (Z.to_nat (i + 1)) l))
      with (sum_upper_list (sublist 0 (i + 1) l)).
    change (sum_upper_list (firstn (Z.to_nat i) l))
      with (sum_upper_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    assert (Happ : forall l1 l2, sum_upper_list (l1 ++ l2) = sum_upper_list l1 + sum_upper_list l2).
    {
      intros l1 l2.
      induction l1 as [|x xs IH]; simpl; lia.
    }
    rewrite Happ.
    simpl.
    assert (Hupper : is_upper (Znth i l 0) = false).
    {
      unfold is_upper.
      destruct (Z.leb 65 (Znth i l 0)) eqn:Hz.
      - apply Z.leb_le in Hz. lia.
      - reflexivity.
    }
    rewrite Hupper.
    lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    rewrite H10.
    assert (HiZnth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    {
      rewrite app_Znth1 by lia.
      reflexivity.
    }
    rewrite HiZnth in H, H0.
    unfold sum_upper_upto.
    change (sum_upper_list (firstn (Z.to_nat (i + 1)) l))
      with (sum_upper_list (sublist 0 (i + 1) l)).
    change (sum_upper_list (firstn (Z.to_nat i) l))
      with (sum_upper_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    assert (Happ : forall l1 l2, sum_upper_list (l1 ++ l2) = sum_upper_list l1 + sum_upper_list l2).
    {
      intros l1 l2.
      induction l1 as [|x xs IH]; simpl; lia.
    }
    rewrite Happ.
    simpl.
    assert (Hupper : is_upper (Znth i l 0) = false).
    {
      unfold is_upper.
      destruct (Z.leb 65 (Znth i l 0)) eqn:Hz1.
      - destruct (Z.leb (Znth i l 0) 90) eqn:Hz2.
        + apply Z.leb_le in Hz2. lia.
        + reflexivity.
      - apply Z.leb_gt in Hz1. lia.
    }
    rewrite Hupper.
    lia.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold problem_66_spec.
    assert (Hi : i = len) by lia.
    subst i.
    rewrite H8.
    unfold sum_upper_upto.
    rewrite firstn_all2.
    2: {
      rewrite Zlength_correct in H2.
      lia.
    }
    reflexivity.
Qed.
