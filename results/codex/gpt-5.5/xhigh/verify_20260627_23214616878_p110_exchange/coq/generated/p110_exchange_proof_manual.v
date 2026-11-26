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
From SimpleC.EE.CAV.verify_20260627_23214616878_p110_exchange Require Import p110_exchange_goal.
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
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hnum : num = count_even_upto i l1 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    assert (Hcount_app :
      forall xs ys : list Z,
        count_even_list (xs ++ ys) = count_even_list xs + count_even_list ys).
    {
      induction xs as [| x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH.
        destruct (even_zb x); lia.
    }
    rewrite (sublist_split 0 (i + 1) i l1) by lia.
    rewrite Hcount_app.
    rewrite (sublist_single 0 i l1) by lia.
    simpl.
    unfold even_zb.
    match goal with
    | Hmod : Z.rem (Znth i l1 0) 2 = 0 |- _ => rewrite Hmod
    end.
    simpl.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hnum : num = count_even_upto i l1 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    assert (Hcount_app :
      forall xs ys : list Z,
        count_even_list (xs ++ ys) = count_even_list xs + count_even_list ys).
    {
      induction xs as [| x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH.
        destruct (even_zb x); lia.
    }
    rewrite (sublist_split 0 (i + 1) i l1) by lia.
    rewrite Hcount_app.
    rewrite (sublist_single 0 i l1) by lia.
    simpl.
    unfold even_zb.
    destruct (Z.eqb_spec (Z.rem (Znth i l1 0) 2) 0); try lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hi : i = lst1_size_pre) by lia.
    subst i.
    match goal with
    | Hnum : num = count_even_upto lst1_size_pre l1 |- _ => rewrite Hnum
    end.
    unfold count_even_upto at 1.
    rewrite (sublist_self l1 lst1_size_pre) by lia.
    unfold count_even_upto, sublist.
    simpl.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_1 : p110_exchange_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hnum : num = count_even_list l1 + count_even_upto i l2 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    assert (Hcount_app :
      forall xs ys : list Z,
        count_even_list (xs ++ ys) = count_even_list xs + count_even_list ys).
    {
      induction xs as [| x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH.
        destruct (even_zb x); lia.
    }
    rewrite (sublist_split 0 (i + 1) i l2) by lia.
    rewrite Hcount_app.
    rewrite (sublist_single 0 i l2) by lia.
    simpl.
    unfold even_zb.
    match goal with
    | Hmod : Z.rem (Znth i l2 0) 2 = 0 |- _ => rewrite Hmod
    end.
    simpl.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_2 : p110_exchange_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hnum : num = count_even_list l1 + count_even_upto i l2 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    assert (Hcount_app :
      forall xs ys : list Z,
        count_even_list (xs ++ ys) = count_even_list xs + count_even_list ys).
    {
      induction xs as [| x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH.
        destruct (even_zb x); lia.
    }
    rewrite (sublist_split 0 (i + 1) i l2) by lia.
    rewrite Hcount_app.
    rewrite (sublist_single 0 i l2) by lia.
    simpl.
    unfold even_zb.
    destruct (Z.eqb_spec (Z.rem (Znth i l2 0) 2) 0); try lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_5 : p110_exchange_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hi : i = lst2_size_pre) by lia.
    subst i.
    match goal with
    | Hnum : num = count_even_list l1 + count_even_upto lst2_size_pre l2 |- _ => rewrite Hnum
    end.
    unfold count_even_upto.
    rewrite (sublist_self l2 lst2_size_pre) by lia.
    reflexivity.
Qed.

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - dump_pre_spatial.
    unfold problem_110_spec, yesno_of_110.
    match goal with
    | Hnum : num = count_even_list l1 + count_even_list l2 |- _ => rewrite Hnum in *
    end.
    match goal with
    | Hlen : Zlength l1 = lst1_size_pre |- _ => rewrite Hlen
    end.
    destruct (Z.leb_spec
      (lst1_size_pre - count_even_list l1)
      (count_even_list l2)).
    + lia.
    + reflexivity.
Qed.

Lemma proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - dump_pre_spatial.
    unfold problem_110_spec, yesno_of_110.
    match goal with
    | Hnum : num = count_even_list l1 + count_even_list l2 |- _ => rewrite Hnum in *
    end.
    match goal with
    | Hlen : Zlength l1 = lst1_size_pre |- _ => rewrite Hlen
    end.
    destruct (Z.leb_spec
      (lst1_size_pre - count_even_list l1)
      (count_even_list l2)).
    + reflexivity.
    + lia.
Qed.
