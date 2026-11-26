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
From SimpleC.EE.CAV.verify_20260609_0223049131_p023_strlen Require Import p023_strlen_goal.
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
  unfold p023_strlen_entail_wit_2.
  pre_process.
  prop_apply (CharArray.full_Zlength str (n + 1) (l ++ (0 :: nil))).
  Intros.
  destruct (Z_lt_ge_dec i n) as [Hlt | Hge].
  - assert (i < n) by lia.
    entailer!.
  - assert (i = n) by lia.
    subst i.
    exfalso.
    match goal with
    | Hnz : Positional.Znth n (l ++ BinNums.Z0 :: nil) BinNums.Z0 <> BinNums.Z0 |- _ =>
        rewrite app_Znth2 in Hnz by (rewrite Zlength_app in HZ; simpl in HZ; lia);
        simpl in Hnz; contradiction
    end.
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  unfold p023_strlen_return_wit_1.
  pre_process.
  prop_apply (CharArray.full_Zlength str (n + 1) (l ++ (0 :: nil))).
  Intros.
  destruct (Z_lt_ge_dec i n) as [Hlt | Hge].
  - exfalso.
    match goal with
    | Hpre : forall k : BinNums.Z, ((0 <= k) /\ (k < i)) -> Positional.Znth k l BinNums.Z0 <> BinNums.Z0,
      Hnz : Positional.Znth i (l ++ BinNums.Z0 :: nil) BinNums.Z0 = BinNums.Z0 |- _ =>
        rewrite app_Znth1 in Hnz by (rewrite Zlength_app in HZ; simpl in HZ; lia);
        specialize (Hpre i);
        assert (0 <= i /\ i < i) by lia;
        specialize (Hpre H0);
        rewrite Hnz in Hpre;
        contradiction
    end.
  - assert (i = n) by lia.
    subst i.
    match goal with
    | Hpre : forall k : BinNums.Z, ((0 <= k) /\ (k < n)) -> Positional.Znth k l BinNums.Z0 <> BinNums.Z0 |- _ =>
        split; [|split; [|split]];
        try (try (intro k; intro Hk; apply Hpre; lia))
    end.
    + intros k [Hk0 Hkn].
      apply Hpre.
      lia.
    + reflexivity.
    + reflexivity.
    + entailer!.
Qed.
