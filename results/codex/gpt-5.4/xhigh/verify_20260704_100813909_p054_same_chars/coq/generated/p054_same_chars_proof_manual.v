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
From SimpleC.EE.CAV.verify_20260704_100813909_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite H, H2.
    cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
    cancel (&("len0") # Int |-> n0).
    cancel (&("len1") # Int |-> n1).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold same_chars_prefix.
    intros k Hk.
    lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold same_chars_prefix in *.
    intros k Hk.
    assert (0 <= k < i \/ k = i) as [[Hki0 Hkii] | Hki] by lia.
    + apply H18; lia.
    + subst k.
      rewrite app_Znth1 in H2 by (rewrite H10; lia).
      exact H2.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      assert (i = n0) by lia.
      subst i.
      unfold same_chars_all.
      rewrite H4.
      exact H12.
    + dump_pre_spatial.
      unfold same_chars_prefix.
      intros k Hk.
      lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold same_chars_prefix in *.
    intros k Hk.
    assert (0 <= k < i \/ k = i) as [[Hki0 Hkii] | Hki] by lia.
    + apply H19; lia.
    + subst k.
      rewrite app_Znth1 in H2 by (rewrite H11; lia).
      exact H2.
Qed.

Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    assert (Hsame_all_in : forall s_from s_to z,
              same_chars_all s_from s_to -> In z s_from -> In z s_to).
    {
      intros s_from s_to z Hsame Hin.
      destruct (in_split z s_from Hin) as [pre [suf Heq]].
      subst s_from.
      unfold same_chars_all, same_chars_prefix in Hsame.
      specialize (Hsame (Zlength pre)).
      assert (Hpre_bound : 0 <= Zlength pre < Zlength (pre ++ z :: suf)).
      {
        split.
        - apply Zlength_nonneg.
        - rewrite Zlength_app, Zlength_cons.
          pose proof (Zlength_nonneg suf).
          lia.
      }
      specialize (Hsame Hpre_bound).
      rewrite app_Znth2 in Hsame by lia.
      replace (Zlength pre - Zlength pre) with 0 in Hsame by lia.
      rewrite Znth0_cons in Hsame.
      exact Hsame.
    }
    assert (Hi : i = n1) by lia.
    subst i.
    assert (Hsame10 : same_chars_all l1 l0).
    {
      unfold same_chars_all, same_chars_prefix in *.
      rewrite H5.
      intros k Hk.
      apply H13.
      lia.
    }
    assert (Hlist_map : forall l : list Z,
              list_ascii_of_string (string_of_list l) = map ascii_of l) by
      (intro l;
       induction l as [| a l IHl];
       cbn [string_of_list list_ascii_of_string map];
       [reflexivity | rewrite IHl; reflexivity]).
    pose proof (Hlist_map l0) as Hlist0.
    pose proof (Hlist_map l1) as Hlist1.
    unfold problem_54_spec.
    rewrite Hlist0, Hlist1.
    split.
    + intros _ c.
      split; intro Hc.
      * apply in_map_iff in Hc.
        destruct Hc as [z [Hzc HzIn]].
        apply in_map_iff.
        exists z.
        split.
        -- exact Hzc.
        -- apply Hsame_all_in with (s_from := l0); assumption.
      * apply in_map_iff in Hc.
        destruct Hc as [z [Hzc HzIn]].
        apply in_map_iff.
        exists z.
        split.
        -- exact Hzc.
        -- apply Hsame_all_in with (s_from := l1); assumption.
    + intros _.
      unfold bool_of.
      reflexivity.
Qed.

Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    assert (Hlist_map : forall l : list Z,
              list_ascii_of_string (string_of_list l) = map ascii_of l) by
      (intro l;
       induction l as [| a l IHl];
       cbn [string_of_list list_ascii_of_string map];
       [reflexivity | rewrite IHl; reflexivity]).
    pose proof (Hlist_map l0) as Hlist0.
    pose proof (Hlist_map l1) as Hlist1.
    assert (HZnth_in : forall l k, 0 <= k < Zlength l -> In (Znth k l 0) l).
    {
      intros l.
      induction l as [| a l IH]; intros k Hk.
      - rewrite Zlength_nil in Hk.
        lia.
      - rewrite Zlength_cons in Hk.
        destruct (Z.eq_dec k 0) as [-> | Hneq].
        + rewrite Znth0_cons.
          left; reflexivity.
        + assert (k > 0) by lia.
          rewrite Znth_cons by lia.
          right.
          apply IH.
          lia.
    }
    assert (Hascii_in_range : forall l z, ascii_range l -> In z l -> 0 <= z < 256).
    {
      intros l z Hrange Hin.
      destruct (in_split z l Hin) as [pre [suf Heq]].
      subst l.
      specialize (Hrange (Zlength pre)).
      assert (Hpre_bound : 0 <= Zlength pre < Zlength (pre ++ z :: suf)).
      {
        split.
        - apply Zlength_nonneg.
        - rewrite Zlength_app, Zlength_cons.
          pose proof (Zlength_nonneg suf).
          lia.
      }
      specialize (Hrange Hpre_bound).
      rewrite app_Znth2 in Hrange by lia.
      replace (Zlength pre - Zlength pre) with 0 in Hrange by lia.
      rewrite Znth0_cons in Hrange.
      exact Hrange.
    }
    assert (Hascii_inj : forall z1 z2,
              0 <= z1 < 256 ->
              0 <= z2 < 256 ->
              ascii_of z1 = ascii_of z2 ->
              z1 = z2).
    {
      intros z1 z2 Hz1 Hz2 Heq.
      unfold ascii_of in Heq.
      apply (f_equal nat_of_ascii) in Heq.
      assert (Hz1nat : (Z.to_nat z1 < 256)%nat).
      {
        replace 256%nat with (Z.to_nat 256) by reflexivity.
        apply Z2Nat.inj_lt; lia.
      }
      assert (Hz2nat : (Z.to_nat z2 < 256)%nat).
      {
        replace 256%nat with (Z.to_nat 256) by reflexivity.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite nat_ascii_embedding in Heq by exact Hz1nat.
      rewrite nat_ascii_embedding in Heq by exact Hz2nat.
      apply Z2Nat.inj; lia.
    }
    assert (Hzapp : Znth i (l1 ++ 0 :: nil) 0 = Znth i l1 0).
    {
      rewrite app_Znth1 by (rewrite H10; lia).
      reflexivity.
    }
    rewrite Hzapp in H1.
    unfold char_in in H1.
    unfold problem_54_spec.
    rewrite Hlist0, Hlist1.
    split.
    + intros Hfalse.
      discriminate.
    + intros Hall.
      exfalso.
      set (z := Znth i l1 0) in *.
      destruct (Hall (ascii_of z)) as [_ Hback].
      assert (Hin1 : In (ascii_of z) (map ascii_of l1)).
      {
        apply in_map.
        apply HZnth_in.
        rewrite H10.
        subst z.
        lia.
      }
      specialize (Hback Hin1).
      apply in_map_iff in Hback.
      destruct Hback as [z0 [Hz0eq Hz0in]].
      assert (Hz0range : 0 <= z0 < 256).
      {
        apply Hascii_in_range with (l := l0); assumption.
      }
      assert (Hzrange : 0 <= z < 256).
      {
        subst z.
        apply H12.
        rewrite H10.
        lia.
      }
      assert (z0 = z).
      {
        apply Hascii_inj; try assumption.
      }
      subst z0.
      apply H1.
      exact Hz0in.
Qed.

Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    assert (Hlist_map : forall l : list Z,
              list_ascii_of_string (string_of_list l) = map ascii_of l) by
      (intro l;
       induction l as [| a l IHl];
       cbn [string_of_list list_ascii_of_string map];
       [reflexivity | rewrite IHl; reflexivity]).
    pose proof (Hlist_map l0) as Hlist0.
    pose proof (Hlist_map l1) as Hlist1.
    assert (HZnth_in : forall l k, 0 <= k < Zlength l -> In (Znth k l 0) l).
    {
      intros l.
      induction l as [| a l IH]; intros k Hk.
      - rewrite Zlength_nil in Hk.
        lia.
      - rewrite Zlength_cons in Hk.
        destruct (Z.eq_dec k 0) as [-> | Hneq].
        + rewrite Znth0_cons.
          left; reflexivity.
        + assert (k > 0) by lia.
          rewrite Znth_cons by lia.
          right.
          apply IH.
          lia.
    }
    assert (Hascii_in_range : forall l z, ascii_range l -> In z l -> 0 <= z < 256).
    {
      intros l z Hrange Hin.
      destruct (in_split z l Hin) as [pre [suf Heq]].
      subst l.
      specialize (Hrange (Zlength pre)).
      assert (Hpre_bound : 0 <= Zlength pre < Zlength (pre ++ z :: suf)).
      {
        split.
        - apply Zlength_nonneg.
        - rewrite Zlength_app, Zlength_cons.
          pose proof (Zlength_nonneg suf).
          lia.
      }
      specialize (Hrange Hpre_bound).
      rewrite app_Znth2 in Hrange by lia.
      replace (Zlength pre - Zlength pre) with 0 in Hrange by lia.
      rewrite Znth0_cons in Hrange.
      exact Hrange.
    }
    assert (Hascii_inj : forall z1 z2,
              0 <= z1 < 256 ->
              0 <= z2 < 256 ->
              ascii_of z1 = ascii_of z2 ->
              z1 = z2).
    {
      intros z1 z2 Hz1 Hz2 Heq.
      unfold ascii_of in Heq.
      apply (f_equal nat_of_ascii) in Heq.
      assert (Hz1nat : (Z.to_nat z1 < 256)%nat).
      {
        replace 256%nat with (Z.to_nat 256) by reflexivity.
        apply Z2Nat.inj_lt; lia.
      }
      assert (Hz2nat : (Z.to_nat z2 < 256)%nat).
      {
        replace 256%nat with (Z.to_nat 256) by reflexivity.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite nat_ascii_embedding in Heq by exact Hz1nat.
      rewrite nat_ascii_embedding in Heq by exact Hz2nat.
      apply Z2Nat.inj; lia.
    }
    assert (Hzapp : Znth i (l0 ++ 0 :: nil) 0 = Znth i l0 0).
    {
      rewrite app_Znth1 by (rewrite H9; lia).
      reflexivity.
    }
    rewrite Hzapp in H1.
    unfold char_in in H1.
    unfold problem_54_spec.
    rewrite Hlist0, Hlist1.
    split.
    + intros Hfalse.
      discriminate.
    + intros Hall.
      exfalso.
      set (z := Znth i l0 0) in *.
      destruct (Hall (ascii_of z)) as [Hforth _].
      assert (Hin0 : In (ascii_of z) (map ascii_of l0)).
      {
        apply in_map.
        apply HZnth_in.
        rewrite H9.
        subst z.
        lia.
      }
      specialize (Hforth Hin0).
      apply in_map_iff in Hforth.
      destruct Hforth as [z1 [Hz1eq Hz1in]].
      assert (Hz1range : 0 <= z1 < 256).
      {
        apply Hascii_in_range with (l := l1); assumption.
      }
      assert (Hzrange : 0 <= z < 256).
      {
        subst z.
        apply H11.
        rewrite H9.
        lia.
      }
      assert (z1 = z).
      {
        apply Hascii_inj; try assumption.
      }
      subst z1.
      apply H1.
      exact Hz1in.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process.
  split_pures.
  all: try (dump_pre_spatial; assumption).
  - dump_pre_spatial.
    intros k Hk.
    destruct H8 as [_ Hnz].
    apply Hnz.
    rewrite H3.
    exact Hk.
  - dump_pre_spatial.
    destruct H8 as [Hzlen Hnz].
    rewrite H3 in Hzlen.
    split.
    + apply Hnz.
      lia.
    + apply Hnz.
      lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process.
  split_pures.
  all: try (dump_pre_spatial; assumption).
  - dump_pre_spatial.
    intros k Hk.
    destruct H12 as [_ Hnz].
    apply Hnz.
    rewrite H7.
    exact Hk.
  - dump_pre_spatial.
    destruct H12 as [Hzlen Hnz].
    rewrite H7 in Hzlen.
    split.
    + apply Hnz.
      lia.
    + apply Hnz.
      lia.
Qed.
