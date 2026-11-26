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
From SimpleC.EE.CAV.verify_20260609_19000717553_p110_exchange Require Import p110_exchange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p110_exchange.
Local Open Scope sac.

Lemma proof_of_p110_exchange_safety_wit_6 : p110_exchange_safety_wit_6.
Proof.
  pre_process.
  assert (Hbound : forall l : list Z, count_even_list l <= Z.of_nat (length l)).
  {
    intro l.
    induction l as [|a l IH]; cbn [count_even_list length].
    - reflexivity.
    - destruct (even_zb a); cbn [count_even_list length].
      + rewrite Nat2Z.inj_succ. lia.
      + rewrite Nat2Z.inj_succ. lia.
  }
  assert (Hnum_le : count_even_upto i l1 <= i).
  {
    unfold count_even_upto.
    specialize (Hbound (sublist 0 i l1)).
    rewrite <- Zlength_correct in Hbound.
    assert (Hlen : Zlength (sublist 0 i l1) <= i).
    {
      rewrite Zlength_correct.
      unfold sublist.
      rewrite length_skipn, length_firstn.
      lia.
    }
    lia.
  }
  rename lst1_size into lst1_size_pre.
  split_pures.
  prop_apply (store_int_range (&("lst1_size")) lst1_size_pre).
  entailer!.
  destruct H4 as [_ H4].
  rewrite H3.
  change (Int.max_signed) with 2147483647 in H4.
  change (Int.max_signed) with 2147483647 in *.
  lia.
  assert (Hnonneg : 0 <= num).
  {
    subst num.
    unfold count_even_upto.
    induction (sublist 0 i l1) as [|a l IH]; cbn [count_even_list].
    - lia.
    - destruct (even_zb a); lia.
  }
  entailer!.
Qed.

Lemma proof_of_p110_exchange_safety_wit_14 : p110_exchange_safety_wit_14.
Proof.
  pre_process.
  assert (Hbound : forall l : list Z, count_even_list l <= Z.of_nat (length l)).
  {
    intro l.
    induction l as [|a l IH]; cbn [count_even_list length].
    - reflexivity.
    - destruct (even_zb a); cbn [count_even_list length].
      + rewrite Nat2Z.inj_succ. lia.
      + rewrite Nat2Z.inj_succ. lia.
  }
  prop_apply (IntArray.full_Zlength lst1 lst1_size l1).
  Intros_p Hlen1.
  split_pures.
  prop_apply (store_int_range (&("lst1_size")) lst1_size).
  entailer!.
  assert (Hle1 : count_even_upto lst1_size l1 <= lst1_size).
  {
    assert (Hsize_nonneg : 0 <= lst1_size) by (rewrite <- Hlen1; apply Zlength_nonneg).
    unfold count_even_upto.
    specialize (Hbound (sublist 0 lst1_size l1)).
    rewrite <- Zlength_correct in Hbound.
    assert (Hlen : Zlength (sublist 0 lst1_size l1) <= lst1_size).
    {
      rewrite Zlength_correct.
      unfold sublist.
      rewrite length_skipn, length_firstn.
      lia.
    }
    lia.
  }
  assert (Hle2 : count_even_upto i l2 <= i).
  {
    unfold count_even_upto.
    specialize (Hbound (sublist 0 i l2)).
    rewrite <- Zlength_correct in Hbound.
    assert (Hlen : Zlength (sublist 0 i l2) <= i).
    {
      rewrite Zlength_correct.
      unfold sublist.
      rewrite length_skipn, length_firstn.
      lia.
    }
    lia.
  }
  rename lst1_size into lst1_size_pre.
  rename lst2_size into lst2_size_pre.
  split_pures.
  prop_apply (store_int_range (&("num")) num).
  prop_apply (store_int_range (&("i")) i).
  entailer!.
  lia.
Qed.
