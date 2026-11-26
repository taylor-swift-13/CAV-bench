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
From SimpleC.EE.CAV.verify_20260709_16384210320_p110_exchange Require Import p110_exchange_goal.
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
  CRules.pre_process.
  repeat match goal with
  | |- _ => first [ let H := fresh in Intros_p H | fail 1 ]
  end.
  cbn.
  repeat first [
    apply coq_prop_andp_right; [|assumption]
  | apply coq_prop_andp_right; [|lia]
  | apply coq_prop_andp_right; [|reflexivity]
  ].
  apply derivable1_refl.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_1 : p110_exchange_entail_wit_2_1.
Proof.
  CRules.pre_process.
  repeat match goal with
  | |- _ => first [ let H := fresh in Intros_p H | fail 1 ]
  end.
  repeat first [
    apply coq_prop_andp_right; [|assumption]
  | apply coq_prop_andp_right; [|lia]
  ].
  apply coq_prop_andp_right.
  - apply derivable1_refl.
  - rewrite H15.
    unfold count_even_upto at 1 2.
    assert (Happ : forall xs ys : list Z,
      count_even_list (xs ++ ys) = count_even_list xs + count_even_list ys).
    {
      induction xs as [|x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH. lia.
    }
    rewrite (Length.sublist_split 0 (i + 1) i l1) by lia.
    rewrite (Happ (sublist 0 i l1) (sublist i (i + 1) l1)).
    rewrite (Length.sublist_single 0 i l1) by lia.
    simpl.
    unfold even_zb.
    rewrite H.
    cbn.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  CRules.pre_process.
  repeat match goal with
  | |- _ => first [ let H := fresh in Intros_p H | fail 1 ]
  end.
  repeat first [
    apply coq_prop_andp_right; [|assumption]
  | apply coq_prop_andp_right; [|lia]
  ].
  apply coq_prop_andp_right.
  - apply derivable1_refl.
  - rewrite H15.
    unfold count_even_upto at 1 2.
    assert (Happ : forall xs ys : list Z,
      count_even_list (xs ++ ys) = count_even_list xs + count_even_list ys).
    {
      induction xs as [|x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH. lia.
    }
    rewrite (Length.sublist_split 0 (i + 1) i l1) by lia.
    rewrite (Happ (sublist 0 i l1) (sublist i (i + 1) l1)).
    rewrite (Length.sublist_single 0 i l1) by lia.
    simpl.
    unfold even_zb.
    destruct (Z.eqb_spec (Znth i l1 0 % 2) 0).
    + contradiction.
    + cbn. lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  CRules.pre_process.
  repeat match goal with
  | |- _ => first [ let H := fresh in Intros_p H | fail 1 ]
  end.
  repeat first [
    apply coq_prop_andp_right; [|assumption]
  | apply coq_prop_andp_right; [|lia]
  ].
  apply coq_prop_andp_right.
  - apply derivable1_refl.
  - assert (Hi : i = lst1_size_pre) by lia.
    match goal with
    | Hcount : num = count_even_upto i l1 |- _ =>
        rewrite Hi in Hcount;
        rewrite Hcount
    end.
    assert (Hzero : count_even_upto 0 l2 = 0).
    {
      unfold count_even_upto.
      cbn.
      reflexivity.
    }
    rewrite Hzero.
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_1 : p110_exchange_entail_wit_4_1.
Proof.
  CRules.pre_process.
  repeat match goal with
  | |- _ => first [ let H := fresh in Intros_p H | fail 1 ]
  end.
  repeat first [
    apply coq_prop_andp_right; [|assumption]
  | apply coq_prop_andp_right; [|lia]
  ].
  apply coq_prop_andp_right.
  - apply derivable1_sepcon_comm.
  - rewrite H15.
    assert (Hstep : count_even_upto i l2 + 1 = count_even_upto (i + 1) l2).
    {
      unfold count_even_upto at 1 2.
      assert (Happ : forall xs ys : list Z,
        count_even_list (xs ++ ys) = count_even_list xs + count_even_list ys).
      {
        induction xs as [|x xs IH]; intros ys; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite (Length.sublist_split 0 (i + 1) i l2) by lia.
      rewrite (Happ (sublist 0 i l2) (sublist i (i + 1) l2)).
      rewrite (Length.sublist_single 0 i l2) by lia.
      simpl.
      unfold even_zb.
      rewrite H.
      cbn.
      lia.
    }
    lia.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_2 : p110_exchange_entail_wit_4_2.
Proof.
  CRules.pre_process.
  repeat match goal with
  | |- _ => first [ let H := fresh in Intros_p H | fail 1 ]
  end.
  repeat first [
    apply coq_prop_andp_right; [|assumption]
  | apply coq_prop_andp_right; [|lia]
  ].
  apply coq_prop_andp_right.
  - apply derivable1_sepcon_comm.
  - rewrite H15.
    assert (Hstep : count_even_upto i l2 = count_even_upto (i + 1) l2).
    {
      unfold count_even_upto at 1 2.
      assert (Happ : forall xs ys : list Z,
        count_even_list (xs ++ ys) = count_even_list xs + count_even_list ys).
      {
        induction xs as [|x xs IH]; intros ys; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite (Length.sublist_split 0 (i + 1) i l2) by lia.
      rewrite (Happ (sublist 0 i l2) (sublist i (i + 1) l2)).
      rewrite (Length.sublist_single 0 i l2) by lia.
      simpl.
      unfold even_zb.
      destruct (Z.eqb_spec (Znth i l2 0 % 2) 0).
      + contradiction.
      + cbn. lia.
    }
    lia.
Qed.

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof.
  CRules.pre_process.
  repeat match goal with
  | |- _ => first [ let H := fresh in Intros_p H | fail 1 ]
  end.
  apply coq_prop_andp_right.
  - apply derivable1_refl.
  - assert (Hi : i = lst2_size_pre) by lia.
    assert (Hu1 : count_even_upto lst1_size_pre l1 = count_even_list l1).
    {
      unfold count_even_upto.
      rewrite (Length.sublist_self l1 lst1_size_pre) by (symmetry; exact H6).
      reflexivity.
    }
    assert (Hu2 : count_even_upto i l2 = count_even_list l2).
    {
      rewrite Hi.
      unfold count_even_upto.
      rewrite (Length.sublist_self l2 lst2_size_pre) by (symmetry; exact H7).
      reflexivity.
    }
    rewrite H15 in H.
    rewrite Hu1, Hu2 in H.
    unfold problem_110_spec.
    rewrite H6.
    destruct (Z.leb (lst1_size_pre - count_even_list l1) (count_even_list l2)) eqn:Hleb.
    + apply Z.leb_le in Hleb. lia.
    + unfold yesno_of_110. reflexivity.
Qed.

Lemma proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Proof.
  CRules.pre_process.
  repeat match goal with
  | |- _ => first [ let H := fresh in Intros_p H | fail 1 ]
  end.
  apply coq_prop_andp_right.
  - apply derivable1_refl.
  - assert (Hi : i = lst2_size_pre) by lia.
    assert (Hu1 : count_even_upto lst1_size_pre l1 = count_even_list l1).
    {
      unfold count_even_upto.
      rewrite (Length.sublist_self l1 lst1_size_pre) by (symmetry; exact H6).
      reflexivity.
    }
    assert (Hu2 : count_even_upto i l2 = count_even_list l2).
    {
      rewrite Hi.
      unfold count_even_upto.
      rewrite (Length.sublist_self l2 lst2_size_pre) by (symmetry; exact H7).
      reflexivity.
    }
    rewrite H15 in H.
    rewrite Hu1, Hu2 in H.
    unfold problem_110_spec.
    rewrite H6.
    destruct (Z.leb (lst1_size_pre - count_even_list l1) (count_even_list l2)) eqn:Hleb.
    + unfold yesno_of_110. reflexivity.
    + apply Z.leb_gt in Hleb. lia.
Qed.
