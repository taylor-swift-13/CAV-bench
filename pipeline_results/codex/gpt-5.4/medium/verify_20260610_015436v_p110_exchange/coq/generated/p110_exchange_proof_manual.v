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
From SimpleC.EE.CAV.verify_20260610_015436v_p110_exchange Require Import p110_exchange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p110_exchange.
Local Open Scope sac.

Lemma proof_of_p110_exchange_entail_wit_1 : p110_exchange_entail_wit_1.
Proof. pre_process. Qed. 

Lemma proof_of_p110_exchange_entail_wit_2_1 : p110_exchange_entail_wit_2_1.
Proof.
  pre_process.
  assert (Heven : even_zb (Znth i l1 0) = true).
  { unfold even_zb. apply Z.eqb_eq. exact H. }
  assert (Hcount : count_even_list (sublist 0 (i + 1) l1) = num + 1).
  {
    rewrite sublist_split with (mid := i); try lia.
    rewrite sublist_single with (d := 0); try lia.
    rewrite H7.
    clear H7.
    induction (sublist 0 i l1) as [|a xs IH]; simpl.
    - rewrite Heven. lia.
    - rewrite IH. lia.
  }
  entailer!.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hodd : even_zb (Znth i l1 0) = false).
  { unfold even_zb. apply Z.eqb_neq. exact H. }
  assert (Hcount : count_even_list (sublist 0 (i + 1) l1) = num).
  {
    rewrite sublist_split with (mid := i); try lia.
    rewrite sublist_single with (d := 0); try lia.
    rewrite H7.
    clear H7.
    induction (sublist 0 i l1) as [|a xs IH]; simpl.
    - rewrite Hodd. lia.
    - rewrite IH. lia.
  }
  entailer!.
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = lst1_size) by lia.
  assert (Hsub1 : sublist 0 i l1 = l1).
  { rewrite Hi. apply sublist_self. symmetry. exact H4. }
  assert (Hzero : count_even_list (sublist 0 0 l2) = 0).
  { rewrite Zsublist_nil by lia. reflexivity. }
  assert (Hnumfull : num = count_even_list l1).
  { rewrite H6, Hsub1. reflexivity. }
  assert (Hbudget : num + (lst2_size - 0) <= INT_MAX).
  {
    assert (lst1_size = lst1_size_pre) by lia.
    assert (lst2_size = lst2_size_pre) by lia.
    lia.
  }
  rewrite Hnumfull in H2, H3, H6.
  rewrite Hzero.
  entailer!.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_1 : p110_exchange_entail_wit_4_1.
Proof.
  pre_process.
  assert (Heven : even_zb (Znth i_2 l2 0) = true).
  { unfold even_zb. apply Z.eqb_eq. exact H. }
  assert (Hstep :
            count_even_list (sublist 0 (i_2 + 1) l2) =
            count_even_list (sublist 0 i_2 l2) + 1).
  {
    rewrite sublist_split with (mid := i_2); try lia.
    rewrite sublist_single with (d := 0); try lia.
    induction (sublist 0 i_2 l2) as [|a xs IH]; simpl;
      [unfold even_zb; rewrite H; simpl; reflexivity | rewrite IH; lia].
  }
  assert (Hcount :
            count_even_list (sublist 0 (i_2 + 1) l2) =
            count_even_list l1 + (count_even_list (sublist 0 i_2 l2) + 1)).
  { rewrite Hstep. lia. }
  entailer!.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_2 : p110_exchange_entail_wit_4_2.
Proof.
  pre_process.
  assert (Hodd : even_zb (Znth i_2 l2 0) = false).
  { unfold even_zb. apply Z.eqb_neq. exact H. }
  assert (Hstep :
            count_even_list (sublist 0 (i_2 + 1) l2) =
            count_even_list (sublist 0 i_2 l2)).
  {
    rewrite sublist_split with (mid := i_2); try lia.
    rewrite sublist_single with (d := 0); try lia.
    induction (sublist 0 i_2 l2) as [|a xs IH]; simpl;
      [unfold even_zb; apply Z.eqb_neq in H; rewrite H; simpl; reflexivity | rewrite IH; lia].
  }
  assert (Hcount :
            count_even_list (sublist 0 (i_2 + 1) l2) =
            count_even_list l1 + count_even_list (sublist 0 i_2 l2)).
  { rewrite Hstep. lia. }
  entailer!.
Qed.

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Proof. pre_process. Qed.
