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
From SimpleC.EE.CAV.verify_20260609_16193127199_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p100_make_a_pile.
Local Open Scope sac.

Lemma proof_of_p100_make_a_pile_safety_wit_2 : p100_make_a_pile_safety_wit_2.
Proof.
  pre_process.
  split_pures.
  unfold pile_int_range in *.
  match goal with
  | H : forall i : Z, 0 <= i < ?n_pre -> INT_MIN <= n_pre + 2 * i <= INT_MAX |- _ =>
      pose proof (H i ltac:(lia)) as Hrange
  end.
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  lia.
  entailer!.
Qed.
