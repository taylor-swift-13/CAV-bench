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
From SimpleC.EE.CAV.verify_20260717_1415089804_p083_starts_one_ends Require Import p083_starts_one_ends_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Local Open Scope sac.

Lemma proof_of_starts_one_ends_entail_wit_2 : starts_one_ends_entail_wit_2.
Proof.
  right.
  pre_process.
  subst out.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hi :
        i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | -> ]]]]]].
      * change (180 <= 180000000). lia.
      * change (1800 <= 180000000). lia.
      * change (18000 <= 180000000). lia.
      * change (180000 <= 180000000). lia.
      * change (1800000 <= 180000000). lia.
      * change (18000000 <= 180000000). lia.
      * change (180000000 <= 180000000). lia.
    + dump_pre_spatial.
      assert (Hi :
        i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | -> ]]]]]];
        vm_compute; reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1 : starts_one_ends_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (i = n_pre) by lia.
    subst i out.
    unfold problem_83_spec_z, problem_83_spec.
    intros _.
    right.
    split; [lia |].
    assert (Hbridge :
      Z.to_nat (18 * 10 ^ (n_pre - 2)) =
      (18 * Nat.pow 10 (Z.to_nat (n_pre - 2)))%nat).
    {
      rewrite Z2Nat.inj_mul by lia.
      rewrite Z2Nat.inj_pow by lia.
      reflexivity.
    }
    rewrite Hbridge.
    rewrite Z2Nat.inj_sub by lia.
    reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2 : starts_one_ends_return_wit_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst n_pre.
    unfold problem_83_spec_z, problem_83_spec.
    intros _.
    left.
    split.
    + reflexivity.
    + change (1%nat = 1%nat).
      reflexivity.
Qed.
