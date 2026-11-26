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
From SimpleC.EE.CAV.verify_20260615_18470223180_p098_count_upper Require Import p098_count_upper_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p098_count_upper.
Local Open Scope sac.

Lemma proof_of_p098_count_upper_safety_wit_11 : p098_count_upper_safety_wit_11.
Proof.
  pre_process.
  repeat match goal with
  | H : count = count_upper_even_upto i l |- _ => rename H into Hcount_eq
  | H : i < len |- _ => rename H into Hi_lt_len
  | H : 0 <= i |- _ => rename H into Hi_nonneg
  | H : len < INT_MAX |- _ => rename H into Hlen_lt_int_max
  end.
  assert (Hupto_nonneg : forall n l0, 0 <= count_upper_even_upto_nat n l0).
  {
    intros n0 l0.
    induction n0; simpl.
    - lia.
    - destruct (andb (is_even_index (Z.of_nat n0)) (is_upper_vowel (Znth (Z.of_nat n0) l0 0))); lia.
  }
  assert (Hupto_le : forall n l0, count_upper_even_upto_nat n l0 <= Z.of_nat n).
  {
    intros n0 l0.
    induction n0; simpl.
    - lia.
    - destruct (andb (is_even_index (Z.of_nat n0)) (is_upper_vowel (Znth (Z.of_nat n0) l0 0))); lia.
  }
  assert (Hcount_nonneg : 0 <= count).
  {
    rewrite Hcount_eq.
    unfold count_upper_even_upto.
    apply Hupto_nonneg.
  }
  assert (Hcount_le_i : count <= i).
  {
    rewrite Hcount_eq.
    unfold count_upper_even_upto.
    eapply Z.le_trans.
    - apply Hupto_le.
    - rewrite Z2Nat.id by lia. lia.
  }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.
