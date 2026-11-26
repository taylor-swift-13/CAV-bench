Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_1819533100_p110_exchange Require Import p110_exchange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p110_exchange.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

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
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      assert (Hcount_app: forall a b, count_even_list (a ++ b) = count_even_list a + count_even_list b).
      {
        intros a b; induction a as [|x xs IH]; simpl; [lia |].
        rewrite IH. destruct (even_zb x); lia.
      }
      assert (Hnn : 0 <= Znth i l1 0).
      {
        eapply H9.
        rewrite H6.
        lia.
      }
      assert (Heven : even_zb (Znth i l1 0) = true).
      {
        unfold even_zb.
        apply Z.eqb_eq.
        exact H.
      }
      unfold count_even_upto.
      unfold count_even_upto in H13.
      rewrite (sublist_split 0 (i + 1) i l1) by lia.
      rewrite (sublist_single 0 i l1) by lia.
      rewrite Hcount_app.
      simpl.
      rewrite Heven.
      subst num.
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      assert (Hcount_app: forall a b, count_even_list (a ++ b) = count_even_list a + count_even_list b).
      {
        intros a b; induction a as [|x xs IH]; simpl; [lia |].
        rewrite IH. destruct (even_zb x); lia.
      }
      assert (Hnn : 0 <= Znth i l1 0).
      {
        eapply H9.
        rewrite H6.
        lia.
      }
      assert (Hodd : even_zb (Znth i l1 0) = false).
      {
        unfold even_zb.
        apply Z.eqb_neq.
        exact H.
      }
      unfold count_even_upto.
      unfold count_even_upto in H13.
      rewrite (sublist_split 0 (i + 1) i l1) by lia.
      rewrite (sublist_single 0 i l1) by lia.
      rewrite Hcount_app.
      simpl.
      rewrite Hodd.
      subst num.
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      assert (Hi : i = lst1_size_pre) by lia.
      subst i.
      unfold count_even_upto in H12 |- *.
      rewrite (sublist_self l1 lst1_size_pre) in H12 by (rewrite H5; reflexivity).
      change (sublist 0 0 l2) with (@nil Z).
      simpl.
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_1 : p110_exchange_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      assert (Hcount_app: forall a b, count_even_list (a ++ b) = count_even_list a + count_even_list b).
      {
        intros a b; induction a as [|x xs IH]; simpl; [lia |].
        rewrite IH. destruct (even_zb x); lia.
      }
      assert (Hnn : 0 <= Znth i l2 0).
      {
        eapply H10.
        rewrite H7.
        lia.
      }
      assert (Heven : even_zb (Znth i l2 0) = true).
      {
        unfold even_zb.
        apply Z.eqb_eq.
        exact H.
      }
      unfold count_even_upto.
      unfold count_even_upto in H13.
      rewrite (sublist_split 0 (i + 1) i l2) by lia.
      rewrite (sublist_single 0 i l2) by lia.
      rewrite Hcount_app.
      simpl.
      rewrite Heven.
      subst num.
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_2 : p110_exchange_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      assert (Hcount_app: forall a b, count_even_list (a ++ b) = count_even_list a + count_even_list b).
      {
        intros a b; induction a as [|x xs IH]; simpl; [lia |].
        rewrite IH. destruct (even_zb x); lia.
      }
      assert (Hnn : 0 <= Znth i l2 0).
      {
        eapply H10.
        rewrite H7.
        lia.
      }
      assert (Hodd : even_zb (Znth i l2 0) = false).
      {
        unfold even_zb.
        apply Z.eqb_neq.
        exact H.
      }
      unfold count_even_upto.
      unfold count_even_upto in H13.
      rewrite (sublist_split 0 (i + 1) i l2) by lia.
      rewrite (sublist_single 0 i l2) by lia.
      rewrite Hcount_app.
      simpl.
      rewrite Hodd.
      subst num.
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_5 : p110_exchange_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      assert (Hi : i = lst2_size_pre) by lia.
      subst i.
      unfold count_even_upto in H12.
      rewrite (sublist_self l2 lst2_size_pre) in H12 by (rewrite H6; reflexivity).
      exact H12.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - dump_pre_spatial.
    unfold problem_110_spec, yesno_of_110.
    simpl.
    destruct (Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2)) eqn:Hz.
    + apply Z.leb_le in Hz.
      lia.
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
    simpl.
    destruct (Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2)) eqn:Hz.
    + reflexivity.
    + apply Z.leb_gt in Hz.
      lia.
Qed.
