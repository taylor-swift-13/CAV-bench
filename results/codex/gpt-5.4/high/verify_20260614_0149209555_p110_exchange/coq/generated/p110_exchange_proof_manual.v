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
From SimpleC.EE.CAV.verify_20260614_0149209555_p110_exchange Require Import p110_exchange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p110_exchange.
Local Open Scope sac.

Lemma proof_of_p110_exchange_entail_wit_1 : p110_exchange_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_1 : p110_exchange_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: try (dump_pre_spatial; first [assumption | lia | reflexivity]).
    dump_pre_spatial.
    match goal with
    | Hnum : num = count_even_upto i l1 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    assert (Happ : forall a b, count_even_list (a ++ b) = count_even_list a + count_even_list b).
    { intros a b. induction a as [|x xs IH]; simpl; lia. }
    rewrite (sublist_split 0 (i + 1) i l1) by lia.
    rewrite Happ.
    rewrite (sublist_single 0 i l1) by lia.
    simpl.
    assert (Hevenb : even_zb (Znth i l1 0) = true).
    { unfold even_zb. apply Z.eqb_eq. lia. }
    rewrite Hevenb. lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: try (dump_pre_spatial; first [assumption | lia | reflexivity]).
    dump_pre_spatial.
    match goal with
    | Hnum : num = count_even_upto i l1 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    assert (Happ : forall a b, count_even_list (a ++ b) = count_even_list a + count_even_list b).
    { intros a b. induction a as [|x xs IH]; simpl; lia. }
    rewrite (sublist_split 0 (i + 1) i l1) by lia.
    rewrite Happ.
    rewrite (sublist_single 0 i l1) by lia.
    simpl.
    assert (Hoddb : even_zb (Znth i l1 0) = false).
    { unfold even_zb. apply Z.eqb_neq. lia. }
    rewrite Hoddb. lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = lst1_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: try (dump_pre_spatial; first [assumption | lia | reflexivity]).
Qed.

Lemma proof_of_p110_exchange_entail_wit_4 : p110_exchange_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: try (dump_pre_spatial; first [assumption | lia | reflexivity]).
    dump_pre_spatial.
    match goal with
    | Hnum : num = count_even_upto lst1_size_pre l1 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    unfold sublist.
    simpl.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_5_1 : p110_exchange_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: try (dump_pre_spatial; first [assumption | lia | reflexivity]).
    dump_pre_spatial.
    match goal with
    | Hnum : num = count_even_upto lst1_size_pre l1 + count_even_upto i l2 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    assert (Happ : forall a b, count_even_list (a ++ b) = count_even_list a + count_even_list b).
    { intros a b. induction a as [|x xs IH]; simpl; lia. }
    rewrite (sublist_split 0 (i + 1) i l2) by lia.
    rewrite Happ.
    rewrite (sublist_single 0 i l2) by lia.
    simpl.
    assert (Hevenb : even_zb (Znth i l2 0) = true).
    { unfold even_zb. apply Z.eqb_eq. lia. }
    rewrite Hevenb. lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_5_2 : p110_exchange_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: try (dump_pre_spatial; first [assumption | lia | reflexivity]).
    dump_pre_spatial.
    match goal with
    | Hnum : num = count_even_upto lst1_size_pre l1 + count_even_upto i l2 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    assert (Happ : forall a b, count_even_list (a ++ b) = count_even_list a + count_even_list b).
    { intros a b. induction a as [|x xs IH]; simpl; lia. }
    rewrite (sublist_split 0 (i + 1) i l2) by lia.
    rewrite Happ.
    rewrite (sublist_single 0 i l2) by lia.
    simpl.
    assert (Hoddb : even_zb (Znth i l2 0) = false).
    { unfold even_zb. apply Z.eqb_neq. lia. }
    rewrite Hoddb. lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_6 : p110_exchange_entail_wit_6.
Proof.
  pre_process.
  assert (Hi : i = lst2_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: try (dump_pre_spatial; first [assumption | lia | reflexivity]).
Qed.

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - dump_pre_spatial.
    assert (Hlen1 : Zlength l1 = lst1_size_pre) by lia.
    assert (Hlen2 : Zlength l2 = lst2_size_pre) by lia.
    assert (Hnum : num = count_even_upto lst1_size_pre l1 + count_even_upto lst2_size_pre l2) by lia.
    assert (Hlt : num < lst1_size_pre) by lia.
    assert (Hce1 : count_even_upto lst1_size_pre l1 = count_even_list l1).
    { unfold count_even_upto. rewrite <- Hlen1. unfold sublist. simpl.
      rewrite firstn_all2 by (rewrite Zlength_correct; lia). reflexivity. }
    assert (Hce2 : count_even_upto lst2_size_pre l2 = count_even_list l2).
    { unfold count_even_upto. rewrite <- Hlen2. unfold sublist. simpl.
      rewrite firstn_all2 by (rewrite Zlength_correct; lia). reflexivity. }
    unfold problem_110_spec, yesno_of_110.
    rewrite Hce1, Hce2 in Hnum.
    assert (Hbranch : Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2) = false).
    { apply Z.leb_gt. lia. }
    rewrite Hbranch.
    reflexivity.
Qed.

Lemma proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - dump_pre_spatial.
    assert (Hlen1 : Zlength l1 = lst1_size_pre) by lia.
    assert (Hlen2 : Zlength l2 = lst2_size_pre) by lia.
    assert (Hnum : num = count_even_upto lst1_size_pre l1 + count_even_upto lst2_size_pre l2) by lia.
    assert (Hge : num >= lst1_size_pre) by lia.
    assert (Hce1 : count_even_upto lst1_size_pre l1 = count_even_list l1).
    { unfold count_even_upto. rewrite <- Hlen1. unfold sublist. simpl.
      rewrite firstn_all2 by (rewrite Zlength_correct; lia). reflexivity. }
    assert (Hce2 : count_even_upto lst2_size_pre l2 = count_even_list l2).
    { unfold count_even_upto. rewrite <- Hlen2. unfold sublist. simpl.
      rewrite firstn_all2 by (rewrite Zlength_correct; lia). reflexivity. }
    unfold problem_110_spec, yesno_of_110.
    rewrite Hce1, Hce2 in Hnum.
    assert (Hbranch : Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2) = true).
    { apply Z.leb_le. lia. }
    rewrite Hbranch.
    reflexivity.
Qed.
