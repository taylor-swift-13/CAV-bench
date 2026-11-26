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
From SimpleC.EE.CAV.verify_20260609_1053094883_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

Lemma proof_of_p067_fruit_distribution_safety_wit_12 : p067_fruit_distribution_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  match goal with
  | Hstate : fruit_state_safe l,
    Hcur : cur = fruit_cur_prefix i l |- _ =>
      pose proof Hcur as Hcur_eq;
      destruct Hstate as [Hrange Hupd];
      assert (Hi : 0 <= i < Zlength l) by lia;
      rewrite app_Znth1 in * by lia;
      set (d := Znth i l 0) in *;
      assert (Hdigit : is_digit d) by (unfold is_digit; subst d; lia);
      pose proof (Hupd i Hi) as Hupd_i;
      specialize (Hupd_i Hdigit);
      destruct Hupd_i as [Hneg | Hbound]
  end.
  - rewrite <- Hcur_eq in Hneg; entailer!.
  - rewrite <- Hcur_eq in Hbound.
    unfold int_cur_mul10_bound in *.
    try (rewrite app_Znth1 in * by lia).
    assert (Hupper : cur * 10 + (d - 48) <= 2147483647) by lia.
    assert (Hlower : -2147483648 <= cur * 10 + (d - 48)) by lia.
    entailer!.
    try lia.
Qed.
