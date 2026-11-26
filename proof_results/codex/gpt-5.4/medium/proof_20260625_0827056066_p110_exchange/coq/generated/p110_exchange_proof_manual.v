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
From SimpleC.EE.CAV.proof_20260625_0827056066_p110_exchange Require Import p110_exchange_goal.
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
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      unfold count_even_upto in *.
      rewrite (sublist_split 0 (i + 1) i l1) by lia.
      rewrite (sublist_single 0 i l1) by lia.
      assert (Happ : forall pref x,
        count_even_list (pref ++ x :: nil) =
        count_even_list pref + (if even_zb x then 1 else 0)).
      {
        intros pref x.
        induction pref as [|a pref IH]; simpl; lia.
      }
      rewrite Happ.
      rewrite <- H15.
      unfold even_zb.
      assert (Z.eqb (Z.rem (Znth i l1 0) 2) 0 = true) by (apply Z.eqb_eq; exact H).
      rewrite H16.
      reflexivity.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      unfold count_even_upto in *.
      rewrite (sublist_split 0 (i + 1) i l1) by lia.
      rewrite (sublist_single 0 i l1) by lia.
      assert (Happ : forall pref x,
        count_even_list (pref ++ x :: nil) =
        count_even_list pref + (if even_zb x then 1 else 0)).
      {
        intros pref x.
        induction pref as [|a pref IH]; simpl; lia.
      }
      rewrite Happ.
      rewrite <- H15.
      unfold even_zb.
      assert (Z.eqb (Z.rem (Znth i l1 0) 2) 0 = false) by (apply Z.eqb_neq; exact H).
      rewrite H16.
      lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      assert (i = lst1_size_pre) by lia.
      subst i.
      exact H14.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4 : p110_exchange_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      unfold count_even_upto, sublist in *.
      simpl.
      rewrite H11.
      rewrite Z.add_0_r.
      reflexivity.
Qed.

Lemma proof_of_p110_exchange_entail_wit_5_1 : p110_exchange_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      unfold count_even_upto in *.
      rewrite (sublist_split 0 (i + 1) i l2) by lia.
      rewrite (sublist_single 0 i l2) by lia.
      assert (Happ : forall pref x,
        count_even_list (pref ++ x :: nil) =
        count_even_list pref + (if even_zb x then 1 else 0)).
      {
        intros pref x.
        induction pref as [|a pref IH]; simpl; lia.
      }
      rewrite Happ.
      rewrite H15.
      unfold even_zb.
      assert (Z.eqb (Z.rem (Znth i l2 0) 2) 0 = true) by (apply Z.eqb_eq; exact H).
      rewrite H16.
      lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_5_2 : p110_exchange_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      unfold count_even_upto in *.
      rewrite (sublist_split 0 (i + 1) i l2) by lia.
      rewrite (sublist_single 0 i l2) by lia.
      assert (Happ : forall pref x,
        count_even_list (pref ++ x :: nil) =
        count_even_list pref + (if even_zb x then 1 else 0)).
      {
        intros pref x.
        induction pref as [|a pref IH]; simpl; lia.
      }
      rewrite Happ.
      rewrite H15.
      unfold even_zb.
      assert (Z.eqb (Z.rem (Znth i l2 0) 2) 0 = false) by (apply Z.eqb_neq; exact H).
      rewrite H16.
      lia.
Qed.

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (Hi : i = lst2_size_pre) by lia.
    subst i.
    unfold problem_110_spec.
    unfold count_even_upto in H15.
    rewrite (sublist_self l1 lst1_size_pre) in H15 by lia.
    rewrite (sublist_self l2 lst2_size_pre) in H15 by lia.
    assert (Hleb : Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2) = false).
    { apply Z.leb_gt. lia. }
    rewrite Hleb.
    unfold yesno_of_110.
    reflexivity.
Qed.

Lemma proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (Hi : i = lst2_size_pre) by lia.
    subst i.
    unfold problem_110_spec.
    unfold count_even_upto in H15.
    rewrite (sublist_self l1 lst1_size_pre) in H15 by lia.
    rewrite (sublist_self l2 lst2_size_pre) in H15 by lia.
    assert (Hleb : Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2) = true).
    { apply Z.leb_le. lia. }
    rewrite Hleb.
    unfold yesno_of_110.
    rewrite Z.eqb_refl.
    reflexivity.
Qed.
