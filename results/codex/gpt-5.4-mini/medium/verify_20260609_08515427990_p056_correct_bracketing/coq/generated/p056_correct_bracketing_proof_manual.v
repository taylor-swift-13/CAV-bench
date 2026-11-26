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
From SimpleC.EE.CAV.verify_20260609_08515427990_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge p056_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  split_pures; try lia.
Qed.

Lemma proof_of_p056_correct_bracketing_safety_wit_4 : p056_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  apply split_pure_and_spatial_goals.
  - apply (dump_spatial_left _ (-2147483648 <= level + 1)).
  assert (Hbound_nat : forall n, angle_level_upto_nat n l <= Z.of_nat n).
  {
    induction n; simpl.
    - lia.
    - specialize (IHn).
      assert (Hdelta : angle_delta (Znth (Z.of_nat n) l 0) <= 1).
      {
        unfold angle_delta.
        destruct (Z.eqb_spec (Znth (Z.of_nat n) l 0) 60);
        destruct (Z.eqb_spec (Znth (Z.of_nat n) l 0) 62); lia.
      }
      lia.
  }
  assert (Hlevel_le : level <= i).
  {
    subst level.
    unfold angle_level_upto.
    pose proof (Hbound_nat (Z.to_nat i)) as Hbound_i.
    rewrite <- Z2Nat.id with (n := i) at 2 by lia.
    exact Hbound_i.
  }
  lia.
  - apply (dump_spatial_left _ (level + 1 <= 2147483647)).
    assert (Hbound_nat2 : forall n, angle_level_upto_nat n l <= Z.of_nat n).
    {
      induction n; simpl.
      - lia.
      - specialize (IHn).
        assert (Hdelta : angle_delta (Znth (Z.of_nat n) l 0) <= 1).
        {
          unfold angle_delta.
          destruct (Z.eqb_spec (Znth (Z.of_nat n) l 0) 60);
          destruct (Z.eqb_spec (Znth (Z.of_nat n) l 0) 62); lia.
        }
        lia.
    }
    assert (Hlevel_le2 : level <= i).
    {
      subst level.
      unfold angle_level_upto.
      pose proof (Hbound_nat2 (Z.to_nat i)) as Hbound_i.
      rewrite <- Z2Nat.id with (n := i) at 2 by lia.
      exact Hbound_i.
    }
    assert (Hlevel_le_len : level <= len) by lia.
    assert (Hlen_bound : len + 1 <= 2147483647) by lia.
    lia.
Qed.
