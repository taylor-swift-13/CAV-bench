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
From SimpleC.EE.CAV.verify_20260613_22032413411_p110_exchange Require Import p110_exchange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p110_exchange.
Local Open Scope sac.

(* ----- Helper lemmas about count_even ----- *)

Lemma count_even_list_app : forall l1 l2,
  count_even_list (l1 ++ l2) = count_even_list l1 + count_even_list l2.
Proof.
  induction l1 as [|x xs IH]; intros l2.
  - simpl. lia.
  - simpl. rewrite IH. lia.
Qed.

Lemma count_even_upto_0 : forall l, count_even_upto 0 l = 0.
Proof.
  intros l. unfold count_even_upto. simpl. reflexivity.
Qed.

Lemma count_even_upto_S : forall i l,
  0 <= i < Zlength l ->
  count_even_upto (i + 1) l = count_even_upto i l + (if even_zb (Znth i l 0) then 1 else 0).
Proof.
  intros i l Hi.
  unfold count_even_upto.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite count_even_list_app.
  rewrite (sublist_single 0 i l) by lia.
  simpl. rewrite Z.add_0_r. reflexivity.
Qed.

Lemma count_even_list_length_bound : forall l, count_even_list l <= Zlength l.
Proof.
  induction l as [|x xs IH].
  - rewrite Zlength_nil. simpl. lia.
  - rewrite Zlength_cons. simpl.
    assert (Hbit : (if even_zb x then 1 else 0) <= 1) by (unfold even_zb; destruct (Z.eqb (Z.rem x 2) 0); lia).
    lia.
Qed.

Lemma count_even_upto_bound : forall i l,
  0 <= i ->
  count_even_upto i l <= i.
Proof.
  intros i l Hi.
  unfold count_even_upto.
  pose proof (count_even_list_length_bound (sublist 0 i l)) as H.
  assert (Hlen : Zlength (sublist 0 i l) <= i).
  { rewrite Zlength_sublist' by lia. lia. }
  lia.
Qed.

Lemma count_even_upto_full : forall l,
  count_even_upto (Zlength l) l = count_even_list l.
Proof.
  intros l. unfold count_even_upto. rewrite sublist_self by reflexivity. reflexivity.
Qed.

Lemma problem_110_spec_return1 : forall l1 l2,
  count_even_list l1 + count_even_list l2 >= Zlength l1 ->
  problem_110_spec l1 l2 1.
Proof.
  intros l1 l2 H.
  unfold problem_110_spec.
  assert (Hle : Zlength l1 - count_even_list l1 <= count_even_list l2) by lia.
  destruct (Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2)) eqn:Heq.
  - unfold yesno_of_110. reflexivity.
  - apply Z.leb_gt in Heq. lia.
Qed.

Lemma problem_110_spec_return0 : forall l1 l2,
  count_even_list l1 + count_even_list l2 < Zlength l1 ->
  problem_110_spec l1 l2 0.
Proof.
  intros l1 l2 H.
  unfold problem_110_spec.
  assert (Hgt : Zlength l1 - count_even_list l1 > count_even_list l2) by lia.
  destruct (Z.leb (Zlength l1 - count_even_list l1) (count_even_list l2)) eqn:Heq.
  - apply Z.leb_le in Heq. lia.
  - unfold yesno_of_110. reflexivity.
Qed.

(* ----- Entailment witnesses ----- *)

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
    all: dump_pre_spatial;
         first [ lia
               | rewrite (count_even_upto_S i l1) by lia;
                 unfold even_zb;
                 match goal with
                 | H_eq : _ % 2 = 0 |- _ => rewrite H_eq
                 end;
                 simpl; lia
               | rewrite (count_even_upto_S i l1) by lia;
                 unfold even_zb;
                 match goal with
                 | H_neq : _ % 2 <> 0 |- _ =>
                     replace (Z.eqb (_ % 2) 0) with false
                       by (symmetry; apply Z.eqb_neq; apply H_neq)
                 end;
                 simpl; lia
               ].
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: dump_pre_spatial;
         first [ lia
               | rewrite (count_even_upto_S i l1) by lia;
                 unfold even_zb;
                 match goal with
                 | H_eq : _ % 2 = 0 |- _ => rewrite H_eq
                 end;
                 simpl; lia
               | rewrite (count_even_upto_S i l1) by lia;
                 unfold even_zb;
                 match goal with
                 | H_neq : _ % 2 <> 0 |- _ =>
                     replace (Z.eqb (_ % 2) 0) with false
                       by (symmetry; apply Z.eqb_neq; apply H_neq)
                 end;
                 simpl; lia
               ].
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = lst1_size_pre) by lia.
  subst i.
  assert (Htmp1 : count_even_upto lst1_size_pre l1 = count_even_list l1).
  { assert (Hlen1 : lst1_size_pre = Zlength l1) by (symmetry; assumption).
    rewrite Hlen1. apply count_even_upto_full. }
  assert (Htmp2 : count_even_upto 0 l2 = 0) by apply count_even_upto_0.
  assert (Hlst2 : 0 <= lst2_size_pre) by (pose proof (Zlength_nonneg l2); lia).
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: dump_pre_spatial;
         first [ lia
               | assert (Hbound : count_even_list l1 <= Zlength l1)
                   by apply count_even_list_length_bound;
                 lia
               ].
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_1 : p110_exchange_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: dump_pre_spatial;
         first [ lia
               | rewrite (count_even_upto_S i l2) by lia;
                 unfold even_zb;
                 match goal with
                 | H_eq : _ % 2 = 0 |- _ => rewrite H_eq
                 end;
                 simpl; lia
               | rewrite (count_even_upto_S i l2) by lia;
                 unfold even_zb;
                 match goal with
                 | H_neq : _ % 2 <> 0 |- _ =>
                     replace (Z.eqb (_ % 2) 0) with false
                       by (symmetry; apply Z.eqb_neq; apply H_neq)
                 end;
                 simpl; lia
               ].
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_2 : p110_exchange_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - split_pures.
    all: dump_pre_spatial;
         first [ lia
               | rewrite (count_even_upto_S i l2) by lia;
                 unfold even_zb;
                 match goal with
                 | H_eq : _ % 2 = 0 |- _ => rewrite H_eq
                 end;
                 simpl; lia
               | rewrite (count_even_upto_S i l2) by lia;
                 unfold even_zb;
                 match goal with
                 | H_neq : _ % 2 <> 0 |- _ =>
                     replace (Z.eqb (_ % 2) 0) with false
                       by (symmetry; apply Z.eqb_neq; apply H_neq)
                 end;
                 simpl; lia
               ].
Qed.

(* ----- Return witnesses ----- *)

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = lst2_size_pre) by lia.
  subst i.
  assert (Htmp : count_even_upto lst2_size_pre l2 = count_even_list l2).
  { assert (Hlen2 : lst2_size_pre = Zlength l2) by (symmetry; assumption).
    rewrite Hlen2. apply count_even_upto_full. }
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - dump_pre_spatial.
    apply problem_110_spec_return0.
    lia.
Qed.

Lemma proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = lst2_size_pre) by lia.
  subst i.
  assert (Htmp : count_even_upto lst2_size_pre l2 = count_even_list l2).
  { assert (Hlen2 : lst2_size_pre = Zlength l2) by (symmetry; assumption).
    rewrite Hlen2. apply count_even_upto_full. }
  split_pure_spatial.
  - cancel (IntArray.full lst1_pre lst1_size_pre l1).
    cancel (IntArray.full lst2_pre lst2_size_pre l2).
  - dump_pre_spatial.
    apply problem_110_spec_return1.
    lia.
Qed.
