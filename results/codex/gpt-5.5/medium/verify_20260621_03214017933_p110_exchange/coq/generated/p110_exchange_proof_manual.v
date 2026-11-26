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
From SimpleC.EE.CAV.verify_20260621_03214017933_p110_exchange Require Import p110_exchange_goal.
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
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_even_upto in *.
    assert (sublist 0 (i + 1) l1 = sublist 0 i l1 ++ (Znth i l1 0 :: nil)) as Hsub.
    { rewrite (sublist_split 0 (i + 1) i l1) by lia.
      rewrite (@sublist_single Z 0 i l1) by lia.
      reflexivity. }
    rewrite Hsub.
    assert (forall a b : list Z,
              count_even_list (a ++ b) = count_even_list a + count_even_list b) as Happ.
    { induction a as [| x xs IH]; intros b; simpl; try lia.
      rewrite IH; lia. }
    rewrite Happ.
    simpl.
    destruct (even_zb (Znth i l1 0)) eqn:Hev; simpl; try lia.
    unfold even_zb in Hev.
    rewrite H in Hev.
    discriminate.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_even_upto in *.
    assert (sublist 0 (i + 1) l1 = sublist 0 i l1 ++ (Znth i l1 0 :: nil)) as Hsub.
    { rewrite (sublist_split 0 (i + 1) i l1) by lia.
      rewrite (@sublist_single Z 0 i l1) by lia.
      reflexivity. }
    rewrite Hsub.
    assert (forall a b : list Z,
              count_even_list (a ++ b) = count_even_list a + count_even_list b) as Happ.
    { induction a as [| x xs IH]; intros b; simpl; try lia.
      rewrite IH; lia. }
    rewrite Happ.
    simpl.
    destruct (even_zb (Znth i l1 0)) eqn:Hev; simpl; try lia.
    unfold even_zb in Hev.
    apply Z.eqb_eq in Hev.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_even_upto in H14.
    rewrite sublist_self in H14 by lia.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4 : p110_exchange_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_even_upto.
    rewrite Zsublist_nil by lia.
    simpl.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_5_1 : p110_exchange_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_even_upto in *.
    assert (sublist 0 (i + 1) l2 = sublist 0 i l2 ++ (Znth i l2 0 :: nil)) as Hsub.
    { rewrite (sublist_split 0 (i + 1) i l2) by lia.
      rewrite (@sublist_single Z 0 i l2) by lia.
      reflexivity. }
    rewrite Hsub.
    assert (forall a b : list Z,
              count_even_list (a ++ b) = count_even_list a + count_even_list b) as Happ.
    { induction a as [| x xs IH]; intros b; simpl; try lia.
      rewrite IH; lia. }
    rewrite Happ.
    simpl.
    destruct (even_zb (Znth i l2 0)) eqn:Hev; simpl; try lia.
    unfold even_zb in Hev.
    rewrite H in Hev.
    discriminate.
Qed.

Lemma proof_of_p110_exchange_entail_wit_5_2 : p110_exchange_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_even_upto in *.
    assert (sublist 0 (i + 1) l2 = sublist 0 i l2 ++ (Znth i l2 0 :: nil)) as Hsub.
    { rewrite (sublist_split 0 (i + 1) i l2) by lia.
      rewrite (@sublist_single Z 0 i l2) by lia.
      reflexivity. }
    rewrite Hsub.
    assert (forall a b : list Z,
              count_even_list (a ++ b) = count_even_list a + count_even_list b) as Happ.
    { induction a as [| x xs IH]; intros b; simpl; try lia.
      rewrite IH; lia. }
    rewrite Happ.
    simpl.
    destruct (even_zb (Znth i l2 0)) eqn:Hev; simpl; try lia.
    unfold even_zb in Hev.
    apply Z.eqb_eq in Hev.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_6 : p110_exchange_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_even_upto in H14.
    rewrite sublist_self in H14 by lia.
    lia.
Qed.

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial.
    unfold problem_110_spec, yesno_of_110.
    destruct (Z.leb_spec0 (Zlength l1 - count_even_list l1) (count_even_list l2)); try reflexivity.
    lia.
Qed.

Lemma proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures; dump_pre_spatial.
    unfold problem_110_spec, yesno_of_110.
    destruct (Z.leb_spec0 (Zlength l1 - count_even_list l1) (count_even_list l2)); try reflexivity.
    lia.
Qed.
