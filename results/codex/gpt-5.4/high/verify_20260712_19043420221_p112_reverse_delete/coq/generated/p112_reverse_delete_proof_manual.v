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
From SimpleC.EE.CAV.verify_20260712_19043420221_p112_reverse_delete Require Import p112_reverse_delete_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p112_reverse_delete.
Local Open Scope sac.

Lemma proof_of_reverse_delete_entail_wit_1 : reverse_delete_entail_wit_1.
Proof.
  left.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - entailer!.
    unfold store_string.
    rewrite CharArray.full_empty.
    sep_apply (CharArray.undef_full_to_undef_seg retval_2 (retval + 1)).
    entailer!.
  - entailer!.
    + unfold filter_prefix_state_112.
      split.
      * split; [lia | apply Zlength_nonneg].
      * reflexivity.
    + rewrite PreH4.
      apply string_length_nonneg.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_1 : reverse_delete_entail_wit_2_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - assert (Hfilter_snoc :
          forall l x c,
            filter_not_in_z_112 (l ++ x :: nil) c =
            if char_in_zb_112 x c
            then filter_not_in_z_112 l c
            else filter_not_in_z_112 l c ++ x :: nil).
      { induction l as [|a l IH]; intros x c; simpl.
        - destruct (char_in_zb_112 x c); reflexivity.
        - destruct (char_in_zb_112 a c); simpl; rewrite IH;
            destruct (char_in_zb_112 x c); reflexivity. }
      assert (Hchar_in_false :
          forall x l,
            (forall k, 0 <= k < Zlength l -> Znth k l 0 <> x) ->
            char_in_zb_112 x l = false).
      { intros x l.
        induction l as [|a l IH]; intros Hall; simpl.
        - reflexivity.
        - assert (Ha : a <> x).
          { specialize (Hall 0).
            assert (0 <= 0 < Zlength (a :: l)).
            { rewrite Zlength_cons.
              pose proof (Zlength_nonneg l).
              lia. }
            specialize (Hall H).
            simpl in Hall.
            exact Hall. }
          assert (Hneq : (x =? a)%Z = false).
          { apply Z.eqb_neq. congruence. }
          rewrite Hneq.
          apply IH.
          intros j Hj.
          specialize (Hall (j + 1)).
          assert (0 <= j + 1 < Zlength (a :: l)).
          { rewrite Zlength_cons.
            pose proof (Zlength_nonneg l).
            lia. }
          specialize (Hall H).
          rewrite Znth_cons in Hall by lia.
          replace (j + 1 - 1) with j in Hall by lia.
          exact Hall. }

      set (ch := Znth i (c_string s_l) 0).

      assert (Hch_nz : ch <> 0).
      { subst ch.
        intro Hz.
        assert (Hile : i <= string_length s_l) by (rewrite <- PreH12; exact PreH14).
        pose proof (c_string_zero_index_eq_length s_l i PreH6 PreH13 Hile Hz) as Hi.
        lia. }

      assert (Hch_bound : 0 <= ch <= 127).
      { subst ch.
        apply c_string_char_bound; auto.
        rewrite <- PreH12; lia. }

      assert (Hmiss : forall k, 0 <= k < Zlength c_l -> Znth k c_l 0 <> ch).
      { subst ch.
        destruct PreH2 as
          [[j [_ [_ [_ [_ Hret]]]]] | [Hall [[Hzero _] | [_ Hret0]]]].
        - exfalso. rewrite PreH1 in Hret. contradiction.
        - exfalso. apply Hch_nz. exact Hzero.
        - unfold string_length in Hall. exact Hall. }

      assert (Hnotinb : char_in_zb_112 ch c_l = false).
      { apply Hchar_in_false. exact Hmiss. }

      unfold filter_prefix_state_112 in PreH19 |- *.
      destruct PreH19 as [Hrange Hprefix].
      split.
      * assert (Hi_lt : i < string_length s_l) by (rewrite <- PreH12; exact PreH5).
        unfold string_length in Hi_lt.
        destruct Hrange as [Hi0 HiLe].
        split.
        -- lia.
        -- lia.
      * subst ch.
        rewrite Hprefix.
        assert (Hcast :
          signed_last_nbits (Znth i (c_string s_l) 0) 8 =
          Znth i (c_string s_l) 0).
        { apply signed_last_nbits_eq; lia. }
        rewrite Hcast.
        rewrite <- (strncpy_sublist_succ s_l i Hch_nz PreH13 PreH14).
        rewrite Hfilter_snoc.
        rewrite Hnotinb.
        reflexivity.
    + rewrite PreH18.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
  - entailer!.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_2 : reverse_delete_entail_wit_2_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - entailer!.
    assert (Hfilter_snoc :
        forall l x c,
          filter_not_in_z_112 (l ++ x :: nil) c =
          if char_in_zb_112 x c
          then filter_not_in_z_112 l c
          else filter_not_in_z_112 l c ++ x :: nil).
    { induction l as [|a l IH]; intros x c; simpl.
      - destruct (char_in_zb_112 x c); reflexivity.
      - destruct (char_in_zb_112 a c); simpl; rewrite IH;
          destruct (char_in_zb_112 x c); reflexivity. }

    assert (Hchar_in_true :
        forall x l, In x l -> char_in_zb_112 x l = true).
    { intros x l.
      induction l as [|a l IH]; intros Hin; simpl in *.
      - contradiction.
      - destruct Hin as [<- | Hin].
        + rewrite Z.eqb_refl. reflexivity.
        + destruct (Z.eqb x a); auto. }

    set (ch := Znth i (c_string s_l) 0).

    assert (Hch_nz : ch <> 0).
    { subst ch.
      intro Hz.
      assert (Hile : i <= string_length s_l) by (rewrite <- PreH12; exact PreH14).
      pose proof (c_string_zero_index_eq_length s_l i PreH6 PreH13 Hile Hz) as Hi.
      lia. }

    assert (Hin : In ch c_l).
    { subst ch.
      destruct PreH2 as
        [[j [Hjrange [Hjeq _]]] | [Hall [[Hzero _] | [_ Hret0]]]].
      - rewrite <- Hjeq.
        apply Znth_In_Zlength.
        unfold string_length in Hjrange.
        exact Hjrange.
      - exfalso. apply Hch_nz. exact Hzero.
      - exfalso. apply PreH1. exact Hret0. }

    assert (Hhitb : char_in_zb_112 ch c_l = true).
    { apply Hchar_in_true. exact Hin. }

    unfold filter_prefix_state_112 in PreH19 |- *.
    destruct PreH19 as [Hrange Hprefix].
    split.
    * assert (Hi_lt : i < string_length s_l) by (rewrite <- PreH12; exact PreH5).
      unfold string_length in Hi_lt.
      destruct Hrange as [Hi0 HiLe].
      split.
      -- lia.
      -- lia.
    * subst ch.
      rewrite Hprefix.
      rewrite <- (strncpy_sublist_succ s_l i Hch_nz PreH13 PreH14).
      rewrite Hfilter_snoc.
      rewrite Hhitb.
      reflexivity.
  - entailer!.
Qed.

Lemma proof_of_reverse_delete_entail_wit_3 : reverse_delete_entail_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_reverse_delete_entail_wit_4 : reverse_delete_entail_wit_4.
Proof.
  right.
  pre_process.
  Exists filtered_str_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
Qed.

Lemma proof_of_reverse_delete_entail_wit_5 : reverse_delete_entail_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_reverse_delete_entail_wit_6 : reverse_delete_entail_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_reverse_delete_entail_wit_7_1 : reverse_delete_entail_wit_7_1.
Proof. pre_process. Qed.

Lemma proof_of_reverse_delete_entail_wit_7_2 : reverse_delete_entail_wit_7_2.
Proof. pre_process. Qed.

Lemma proof_of_reverse_delete_entail_wit_8_1 : reverse_delete_entail_wit_8_1.
Proof. pre_process. Qed.

Lemma proof_of_reverse_delete_entail_wit_8_2 : reverse_delete_entail_wit_8_2.
Proof. pre_process. Qed.

Lemma proof_of_reverse_delete_return_wit_1 : reverse_delete_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_reverse_delete_return_wit_2 : reverse_delete_return_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_reverse_delete_entail_wit_9_1 : reverse_delete_entail_wit_9_1.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_reverse_delete_entail_wit_9_2 : reverse_delete_entail_wit_9_2.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_reverse_delete_entail_wit_10_1 : reverse_delete_entail_wit_10_1.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_reverse_delete_entail_wit_10_2 : reverse_delete_entail_wit_10_2.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure : reverse_delete_partial_solve_wit_2_pure.
Proof.
  left.
  pre_process.
  rewrite PreH1 in *.
  entailer!.
  pose proof (string_length_nonneg s_l).
  lia.
Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure : reverse_delete_partial_solve_wit_5_pure.
Proof.
  left.
  pre_process.
  entailer!.
  - pose proof (c_string_char_bound s_l i PreH2) as Hbound.
    assert (0 <= i <= string_length s_l) by (rewrite <- PreH8; lia).
    specialize (Hbound H).
    lia.
  - pose proof (c_string_char_bound s_l i PreH2) as Hbound.
    assert (0 <= i <= string_length s_l) by (rewrite <- PreH8; lia).
    specialize (Hbound H).
    lia.
Qed.
