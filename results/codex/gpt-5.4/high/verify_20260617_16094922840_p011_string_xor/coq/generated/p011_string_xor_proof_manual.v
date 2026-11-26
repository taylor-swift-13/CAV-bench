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
From SimpleC.EE.CAV.verify_20260617_16094922840_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  subst retval_2 retval_3.
  Left.
  Exists l.
  entailer!.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  subst retval_2 retval_3.
  destruct (Z_le_gt_dec na nb) as [Hle | Hgt].
  - Left.
    assert (Heq : na = nb) by lia.
    subst na.
    match goal with
    | Hlen1 : Zlength l1 = _ |- _ => rewrite Hlen1
    end.
    Exists l.
    entailer!.
    intros k Hk.
    match goal with
    | Hnz : forall k : Z, 0 <= k < Zlength l1 -> Znth k l1 0 <> 0 |- _ =>
        apply Hnz
    end.
    match goal with
    | Hlen1 : Zlength l1 = _ |- _ => rewrite Hlen1; exact Hk
    end.
  - Right.
    Exists l.
    entailer!.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output (na + 1) (replace_Znth i 48 out_l_2)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (app l1 (cons 0 nil))).
  Intros_p Hla.
  assert (Hla_len : Zlength l1 = na).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hla. lia. }
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (app l2 (cons 0 nil))).
  Intros_p Hlb.
  assert (Hlb_len : Zlength l2 = nb).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlb. lia. }
  Left.
  Exists (replace_Znth i 48 out_l_2).
  split_pure_spatial.
  - cancel (CharArray.full output (na + 1) (replace_Znth i 48 out_l_2)).
    cancel ((&( "n" )) # Int |-> na).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * specialize (H11 k ltac:(lia)).
        destruct H11 as [[Hll Hout] | [Hll Hout]].
        -- left; split; [assumption |].
           rewrite Znth_replace_Znth_Diff by lia.
           assumption.
        -- right; split; [assumption |].
           rewrite Znth_replace_Znth_Diff by lia.
           assumption.
      * assert (k = i) by lia.
        subst k.
        assert (Hi_eq : Znth i l1 0 = Znth i l2 0).
        { rewrite !app_Znth1 in H by (rewrite ?Hla_len, ?Hlb_len; lia). exact H. }
        left; split; [exact Hi_eq |].
        rewrite Znth_replace_Znth_Same by lia.
        reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output (nb + 1) (replace_Znth i 48 out_l_2)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (app l1 (cons 0 nil))).
  Intros_p Hla.
  assert (Hla_len : Zlength l1 = na).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hla. lia. }
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (app l2 (cons 0 nil))).
  Intros_p Hlb.
  assert (Hlb_len : Zlength l2 = nb).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlb. lia. }
  Right.
  Exists (replace_Znth i 48 out_l_2).
  split_pure_spatial.
  - cancel (CharArray.full output (nb + 1) (replace_Znth i 48 out_l_2)).
    cancel ((&( "n" )) # Int |-> nb).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * specialize (H11 k ltac:(lia)).
        destruct H11 as [[Hll Hout] | [Hll Hout]].
        -- left; split; [assumption |].
           rewrite Znth_replace_Znth_Diff by lia.
           assumption.
        -- right; split; [assumption |].
           rewrite Znth_replace_Znth_Diff by lia.
           assumption.
      * assert (k = i) by lia.
        subst k.
        assert (Hi_eq : Znth i l1 0 = Znth i l2 0).
        { rewrite !app_Znth1 in H by (rewrite ?Hla_len, ?Hlb_len; lia). exact H. }
        left; split; [exact Hi_eq |].
        rewrite Znth_replace_Znth_Same by lia.
        reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_3 : p011_string_xor_entail_wit_3_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output (na + 1) (replace_Znth i 49 out_l_2)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (app l1 (cons 0 nil))).
  Intros_p Hla.
  assert (Hla_len : Zlength l1 = na).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hla. lia. }
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (app l2 (cons 0 nil))).
  Intros_p Hlb.
  assert (Hlb_len : Zlength l2 = nb).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlb. lia. }
  Left.
  Exists (replace_Znth i 49 out_l_2).
  split_pure_spatial.
  - cancel (CharArray.full output (na + 1) (replace_Znth i 49 out_l_2)).
    cancel ((&( "n" )) # Int |-> na).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * specialize (H11 k ltac:(lia)).
        destruct H11 as [[Hll Hout] | [Hll Hout]].
        -- left; split; [assumption |].
           rewrite Znth_replace_Znth_Diff by lia.
           assumption.
        -- right; split; [assumption |].
           rewrite Znth_replace_Znth_Diff by lia.
           assumption.
      * assert (k = i) by lia.
        subst k.
        assert (Hi_neq : Znth i l1 0 <> Znth i l2 0).
        { rewrite !app_Znth1 in H by (rewrite ?Hla_len, ?Hlb_len; lia). exact H. }
        right; split; [exact Hi_neq |].
        rewrite Znth_replace_Znth_Same by lia.
        reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_4 : p011_string_xor_entail_wit_3_4.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output (nb + 1) (replace_Znth i 49 out_l_2)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (app l1 (cons 0 nil))).
  Intros_p Hla.
  assert (Hla_len : Zlength l1 = na).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hla. lia. }
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (app l2 (cons 0 nil))).
  Intros_p Hlb.
  assert (Hlb_len : Zlength l2 = nb).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlb. lia. }
  Right.
  Exists (replace_Znth i 49 out_l_2).
  split_pure_spatial.
  - cancel (CharArray.full output (nb + 1) (replace_Znth i 49 out_l_2)).
    cancel ((&( "n" )) # Int |-> nb).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * specialize (H11 k ltac:(lia)).
        destruct H11 as [[Hll Hout] | [Hll Hout]].
        -- left; split; [assumption |].
           rewrite Znth_replace_Znth_Diff by lia.
           assumption.
        -- right; split; [assumption |].
           rewrite Znth_replace_Znth_Diff by lia.
           assumption.
      * assert (k = i) by lia.
        subst k.
        assert (Hi_neq : Znth i l1 0 <> Znth i l2 0).
        { rewrite !app_Znth1 in H by (rewrite ?Hla_len, ?Hlb_len; lia). exact H. }
        right; split; [exact Hi_neq |].
        rewrite Znth_replace_Znth_Same by lia.
        reflexivity.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = nb) by lia.
  subst i.
  Left.
  Exists (sublist 0 nb out_l_2).
  Exists nb.
  split_pure_spatial.
  - prop_apply (CharArray.full_Zlength output (nb + 1) (replace_Znth nb 0 out_l_2)).
    Intros_p Hlen.
    rewrite Zlength_replace_Znth in Hlen.
    assert (Harray :
      replace_Znth nb 0 out_l_2 = sublist 0 nb out_l_2 ++ 0 :: nil).
    {
      remember (sublist 0 nb out_l_2) as prefix eqn:Hprefix.
      assert (Hprefix_len : Zlength prefix = nb).
      { rewrite Hprefix. rewrite Zlength_sublist0 by lia. lia. }
      assert (Hdecomp : out_l_2 = prefix ++ Znth nb out_l_2 0 :: nil).
      {
        rewrite Hprefix.
        rewrite <- (sublist_single 0 nb out_l_2) by lia.
        rewrite <- (sublist_split 0 (nb + 1) nb out_l_2) by lia.
        rewrite (sublist_self out_l_2 (nb + 1)) by exact (eq_sym Hlen).
        reflexivity.
      }
      rewrite Hdecomp.
      rewrite <- Hprefix_len at 1.
      rewrite replace_Znth_app_r by lia.
      rewrite replace_Znth_nothing by lia.
      replace (Zlength prefix - Zlength prefix) with 0 by lia.
      simpl.
      reflexivity.
    }
    rewrite Harray.
    cancel (CharArray.full output (nb + 1) (sublist 0 nb out_l_2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H10 k ltac:(lia)).
      rewrite Znth_sublist0 by lia.
      destruct H10 as [[_ Hout] | [_ Hout]]; lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H10 k ltac:(lia)).
      rewrite Znth_sublist0 by lia.
      destruct H10 as [[Hll Hout] | [Hll Hout]].
      * left; split; assumption.
      * right; split; assumption.
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = na) by lia.
  subst i.
  Right.
  Exists (sublist 0 na out_l_2).
  Exists na.
  split_pure_spatial.
  - prop_apply (CharArray.full_Zlength output (na + 1) (replace_Znth na 0 out_l_2)).
    Intros_p Hlen.
    rewrite Zlength_replace_Znth in Hlen.
    assert (Harray :
      replace_Znth na 0 out_l_2 = sublist 0 na out_l_2 ++ 0 :: nil).
    {
      remember (sublist 0 na out_l_2) as prefix eqn:Hprefix.
      assert (Hprefix_len : Zlength prefix = na).
      { rewrite Hprefix. rewrite Zlength_sublist0 by lia. lia. }
      assert (Hdecomp : out_l_2 = prefix ++ Znth na out_l_2 0 :: nil).
      {
        rewrite Hprefix.
        rewrite <- (sublist_single 0 na out_l_2) by lia.
        rewrite <- (sublist_split 0 (na + 1) na out_l_2) by lia.
        rewrite (sublist_self out_l_2 (na + 1)) by exact (eq_sym Hlen).
        reflexivity.
      }
      rewrite Hdecomp.
      rewrite <- Hprefix_len at 1.
      rewrite replace_Znth_app_r by lia.
      rewrite replace_Znth_nothing by lia.
      replace (Zlength prefix - Zlength prefix) with 0 by lia.
      simpl.
      reflexivity.
    }
    rewrite Harray.
    cancel (CharArray.full output (na + 1) (sublist 0 na out_l_2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H10 k ltac:(lia)).
      rewrite Znth_sublist0 by lia.
      destruct H10 as [[_ Hout] | [_ Hout]]; lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H10 k ltac:(lia)).
      rewrite Znth_sublist0 by lia.
      destruct H10 as [[Hll Hout] | [Hll Hout]].
      * left; split; assumption.
      * right; split; assumption.
Qed.
