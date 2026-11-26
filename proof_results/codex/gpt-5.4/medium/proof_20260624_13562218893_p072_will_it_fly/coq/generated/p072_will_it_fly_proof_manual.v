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
From SimpleC.EE.CAV.proof_20260624_13562218893_p072_will_it_fly Require Import p072_will_it_fly_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p072_will_it_fly.
Local Open Scope sac.

Lemma proof_of_p072_will_it_fly_safety_wit_7 : p072_will_it_fly_safety_wit_7.
Proof.
  pre_process.
  pose proof (H5 (i + 1)) as Hrange.
  assert (Hstep_bound : 0 <= i + 1 <= Zlength lv) by lia.
  specialize (Hrange Hstep_bound).
  rewrite (sublist_split 0 (i + 1) i lv) in Hrange by lia.
  rewrite sum_app in Hrange.
  rewrite (sublist_single 0 i lv) in Hrange by lia.
  simpl in Hrange.
  rewrite <- H8 in Hrange.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_1 : p072_will_it_fly_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_2 : p072_will_it_fly_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H8.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * apply H9. lia.
      * assert (k = i) by lia.
        subst k.
        exact H.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_1 : p072_will_it_fly_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - unfold problem_72_spec.
    assert (Hi : i = q_size_pre) by lia.
    assert (Hlen : i = Zlength lv) by lia.
    assert (Hsum : s = sum lv).
    {
      rewrite H8.
      rewrite Hlen.
      rewrite sublist_self by reflexivity.
      reflexivity.
    }
    assert (Hrev_Znth : forall k : Z,
      0 <= k < Zlength lv ->
      Znth k (rev lv) 0 = Znth (Zlength lv - 1 - k) lv 0).
    {
      intros k Hk.
      unfold Znth.
      assert (Hk_nat : (Z.to_nat k < length lv)%nat).
      {
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
      }
      rewrite rev_nth by exact Hk_nat.
      f_equal.
      rewrite Zlength_correct in Hk |- *.
      lia.
    }
    assert (Hpal : lv = rev lv).
    {
      apply (proj2 (list_eq_ext lv (rev lv) 0)).
      split.
      - repeat rewrite Zlength_correct.
        rewrite length_rev.
        reflexivity.
      - intros k Hk.
        rewrite Hrev_Znth by exact Hk.
        rewrite <- H3.
        apply H9.
        lia.
    }
    assert (Hfold : forall l acc, fold_left Z.add l acc = acc + sum l).
    {
      intros l.
      induction l as [|a l IH]; intros acc.
      - simpl. lia.
      - simpl. rewrite IH. lia.
    }
    split.
    + right.
      reflexivity.
    + split.
      * intros _.
        split.
        -- exact Hpal.
        -- rewrite Hfold.
           simpl.
           rewrite <- Hsum.
           exact H.
      * intros _.
        reflexivity.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_2 : p072_will_it_fly_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - unfold problem_72_spec.
    assert (Hi : i = q_size_pre) by lia.
    assert (Hlen : i = Zlength lv) by lia.
    assert (Hsum : s = sum lv).
    {
      rewrite H8.
      rewrite Hlen.
      rewrite sublist_self by reflexivity.
      reflexivity.
    }
    assert (Hfold : forall l acc, fold_left Z.add l acc = acc + sum l).
    {
      intros l.
      induction l as [|a l IH]; intros acc.
      - simpl. lia.
      - simpl. rewrite IH. lia.
    }
    split.
    + left.
      reflexivity.
    + split.
      * discriminate.
      * intros [_ Hwt].
        exfalso.
        rewrite Hfold in Hwt.
        simpl in Hwt.
        rewrite <- Hsum in Hwt.
        lia.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_3 : p072_will_it_fly_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - unfold problem_72_spec.
    assert (Hrev_Znth : forall k : Z,
      0 <= k < Zlength lv ->
      Znth k (rev lv) 0 = Znth (Zlength lv - 1 - k) lv 0).
    {
      intros k Hk.
      unfold Znth.
      assert (Hk_nat : (Z.to_nat k < length lv)%nat).
      {
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
      }
      rewrite rev_nth by exact Hk_nat.
      f_equal.
      rewrite Zlength_correct in Hk |- *.
      lia.
    }
    split.
    + left.
      reflexivity.
    + split.
      * discriminate.
      * intros [Hpal _].
        exfalso.
        assert (Hi_range : 0 <= i < Zlength lv) by lia.
        rewrite H3 in H.
        assert (Heq : Znth i lv 0 = Znth (Zlength lv - 1 - i) lv 0).
        {
          assert (Heq_rev : Znth i lv 0 = Znth i (rev lv) 0).
          {
            rewrite Hpal at 1.
            reflexivity.
          }
          rewrite Hrev_Znth in Heq_rev by exact Hi_range.
          exact Heq_rev.
        }
        apply H.
        exact Heq.
Qed.
