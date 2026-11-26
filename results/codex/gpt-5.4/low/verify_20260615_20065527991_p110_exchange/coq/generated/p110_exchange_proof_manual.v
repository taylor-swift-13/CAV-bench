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
From SimpleC.EE.CAV.verify_20260615_20065527991_p110_exchange Require Import p110_exchange_goal.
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
  prop_apply (IntArray.full_Zlength lst1_pre).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happend :
        forall prefix x,
          count_even_list (prefix ++ x :: nil) =
          count_even_list prefix + (if even_zb x then 1 else 0)).
      {
        intros prefix x.
        induction prefix as [|a prefix IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite H3.
      unfold count_even_upto.
      assert (Hi : i + 1 <= Zlength l1) by (rewrite Hlen; lia).
      rewrite (sublist_split 0 (i + 1) i l1) by lia.
      rewrite (sublist_single 0 i l1) by lia.
      rewrite Happend.
      unfold even_zb.
      rewrite H.
      simpl.
      lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength lst1_pre).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happend :
        forall prefix x,
          count_even_list (prefix ++ x :: nil) =
          count_even_list prefix + (if even_zb x then 1 else 0)).
      {
        intros prefix x.
        induction prefix as [|a prefix IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite H3.
      unfold count_even_upto.
      assert (Hi : i + 1 <= Zlength l1) by (rewrite Hlen; lia).
      rewrite (sublist_split 0 (i + 1) i l1) by lia.
      rewrite (sublist_single 0 i l1) by lia.
      assert (Heven_false : even_zb (Znth i l1 0) = false).
      { unfold even_zb. apply Z.eqb_neq. exact H. }
      rewrite Happend.
      rewrite Heven_false.
      simpl.
      lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    + dump_pre_spatial. lia.
    + prop_apply (IntArray.full_Zlength lst2_pre).
      Intros_p Hlen2.
      dump_pre_spatial.
      rewrite <- Hlen2.
      apply Zlength_nonneg.
    + prop_apply (IntArray.full_Zlength lst1_pre).
      Intros_p Hlen1.
      dump_pre_spatial.
      assert (Hi : i = lst1_size_pre) by lia.
      subst i.
      rewrite H2.
      unfold count_even_upto.
      rewrite <- Hlen1.
      rewrite sublist_self by reflexivity.
      simpl.
      lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_1 : p110_exchange_entail_wit_4_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength lst2_pre).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst2_pre lst2_size_pre l2).
    cancel (IntArray.full lst1_pre lst1_size_pre l1).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happend :
        forall prefix x,
          count_even_list (prefix ++ x :: nil) =
          count_even_list prefix + (if even_zb x then 1 else 0)).
      {
        intros prefix x.
        induction prefix as [|a prefix IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite H3.
      unfold count_even_upto.
      assert (Hi : i + 1 <= Zlength l2) by (rewrite Hlen; lia).
      rewrite (sublist_split 0 (i + 1) i l2) by lia.
      rewrite (sublist_single 0 i l2) by lia.
      rewrite Happend.
      unfold even_zb.
      rewrite H.
      simpl.
      lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_2 : p110_exchange_entail_wit_4_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength lst2_pre).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst2_pre lst2_size_pre l2).
    cancel (IntArray.full lst1_pre lst1_size_pre l1).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happend :
        forall prefix x,
          count_even_list (prefix ++ x :: nil) =
          count_even_list prefix + (if even_zb x then 1 else 0)).
      {
        intros prefix x.
        induction prefix as [|a prefix IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite H3.
      unfold count_even_upto.
      assert (Hi : i + 1 <= Zlength l2) by (rewrite Hlen; lia).
      rewrite (sublist_split 0 (i + 1) i l2) by lia.
      rewrite (sublist_single 0 i l2) by lia.
      assert (Heven_false : even_zb (Znth i l2 0) = false).
      { unfold even_zb. apply Z.eqb_neq. exact H. }
      rewrite Happend.
      rewrite Heven_false.
      simpl.
      lia.
Qed.

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength lst1_pre).
  Intros_p Hlen1.
  prop_apply (IntArray.full_Zlength lst2_pre).
  Intros_p Hlen2.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - dump_pre_spatial.
    assert (Hi : i = lst2_size_pre) by lia.
    subst i.
    rewrite <- Hlen2 in H3.
    unfold count_even_upto in H3.
    rewrite sublist_self in H3 by reflexivity.
    unfold problem_110_spec.
    unfold yesno_of_110.
    simpl.
    destruct (Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2)) eqn:Hleb.
    + apply Z.leb_le in Hleb. lia.
    + reflexivity.
Qed.

Lemma proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength lst1_pre).
  Intros_p Hlen1.
  prop_apply (IntArray.full_Zlength lst2_pre).
  Intros_p Hlen2.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - dump_pre_spatial.
    assert (Hi : i = lst2_size_pre) by lia.
    subst i.
    rewrite <- Hlen2 in H3.
    unfold count_even_upto in H3.
    rewrite sublist_self in H3 by reflexivity.
    unfold problem_110_spec.
    unfold yesno_of_110.
    simpl.
    destruct (Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2)) eqn:Hleb.
    + reflexivity.
    + apply Z.leb_gt in Hleb. lia.
Qed.
