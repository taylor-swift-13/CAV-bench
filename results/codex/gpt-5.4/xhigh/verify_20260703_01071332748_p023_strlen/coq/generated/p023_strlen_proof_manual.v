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
From SimpleC.EE.CAV.verify_20260703_01071332748_p023_strlen Require Import p023_strlen_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p023_strlen.
Local Open Scope sac.

Lemma proof_of_p023_strlen_entail_wit_2 : p023_strlen_entail_wit_2.
Proof.
  pre_process.
  assert (Hi_lt : i < n).
  { destruct (Z_lt_ge_dec i n) as [Hlt | Hge]; auto.
    assert (i = n) by lia.
    subst i.
    exfalso.
    match goal with
    | Hnz : Znth n (app l (cons 0 nil)) 0 <> 0,
      Hlen : Zlength l = n |- _ =>
        rewrite app_Znth2 in Hnz by lia;
        replace (n - Zlength l) with 0 in Hnz by lia;
        contradiction
    end. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; auto.
    intros k Hk.
    destruct (Z.eq_dec k i) as [Heq | Hneq].
    + subst k.
      match goal with
      | Hnz : Znth i (app l (cons 0 nil)) 0 <> 0 |- _ =>
          rewrite app_Znth1 in Hnz by lia;
          exact Hnz
      end.
    + match goal with
      | Hprev : forall k : Z, 0 <= k < i -> Znth k l 0 <> 0 |- _ =>
          apply Hprev; lia
      end.
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq : i = n).
  { destruct (Z_lt_ge_dec i n) as [Hlt | Hge].
    - exfalso.
      match goal with
      | Hzero : Znth i (app l (cons 0 nil)) 0 = 0,
        Hall : forall k : Z, 0 <= k < n -> Znth k l 0 <> 0 |- _ =>
          rewrite app_Znth1 in Hzero by lia;
          specialize (Hall i ltac:(lia));
          contradiction
      end.
    - lia. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; exact Hi_eq.
    + dump_pre_spatial.
      unfold problem_23_spec.
      lia.
Qed.
