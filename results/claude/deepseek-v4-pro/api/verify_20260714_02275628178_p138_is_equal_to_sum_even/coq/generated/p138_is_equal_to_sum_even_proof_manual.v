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
From SimpleC.EE.CAV.verify_20260714_02275628178_p138_is_equal_to_sum_even Require Import p138_is_equal_to_sum_even_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p138_is_equal_to_sum_even.
Local Open Scope sac.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_1 : p138_is_equal_to_sum_even_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    dump_pre_spatial.
    unfold problem_138_spec.
    split.
    + intros Hf. exfalso. apply Hf. reflexivity.
    + intros [Hle Hmod].
      exfalso.
      assert (n_pre % 2 = 0) as Hrem0.
      { apply (Z.rem_mod_eq_0 n_pre 2 ltac:(lia)). exact Hmod. }
      apply H. exact Hrem0.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_2 : p138_is_equal_to_sum_even_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    dump_pre_spatial.
    unfold problem_138_spec.
    split.
    + intros Hf. exfalso. apply Hf. reflexivity.
    + intros [Hle Hmod]. exfalso. lia.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_3 : p138_is_equal_to_sum_even_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    dump_pre_spatial.
    unfold problem_138_spec.
    split.
    + intros _. split; [lia | ].
      apply (Z.rem_mod_eq_0 n_pre 2 ltac:(lia)).
      exact H0.
    + intros [Hle _]. lia.
Qed. 

