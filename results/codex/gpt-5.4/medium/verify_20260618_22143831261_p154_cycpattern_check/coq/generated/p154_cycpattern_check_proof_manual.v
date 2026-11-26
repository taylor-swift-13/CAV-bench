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
From SimpleC.EE.CAV.verify_20260618_22143831261_p154_cycpattern_check Require Import p154_cycpattern_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p154_cycpattern_check.
Local Open Scope sac.

Ltac solve_manual :=
  pre_process;
  repeat first
    [ progress subst
    | lia
    | tauto
    | congruence
    | entailer! ].

Lemma proof_of_rotation_match_at_safety_wit_3 : rotation_match_at_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_rotation_match_at_safety_wit_4 : rotation_match_at_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_1 : rotation_match_at_entail_wit_1.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_1 : rotation_match_at_entail_wit_2_1.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_2 : rotation_match_at_entail_wit_2_2.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_3 : rotation_match_at_entail_wit_2_3.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_4 : rotation_match_at_entail_wit_2_4.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_5 : rotation_match_at_entail_wit_2_5.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_6 : rotation_match_at_entail_wit_2_6.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_7 : rotation_match_at_entail_wit_2_7.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_8 : rotation_match_at_entail_wit_2_8.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_return_wit_1 : rotation_match_at_return_wit_1.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_match_at_return_wit_2 : rotation_match_at_return_wit_2.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_1 : rotation_occurs_at_shift_entail_wit_1.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_1 : rotation_occurs_at_shift_entail_wit_2_1.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_2 : rotation_occurs_at_shift_entail_wit_2_2.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_3 : rotation_occurs_at_shift_entail_wit_2_3.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_4 : rotation_occurs_at_shift_entail_wit_2_4.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_occurs_at_shift_return_wit_1 : rotation_occurs_at_shift_return_wit_1.
Proof. solve_manual. Qed.

Lemma proof_of_rotation_occurs_at_shift_return_wit_2 : rotation_occurs_at_shift_return_wit_2.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_1 : p154_cycpattern_check_entail_wit_1.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_1 : p154_cycpattern_check_entail_wit_2_1.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_2 : p154_cycpattern_check_entail_wit_2_2.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_3 : p154_cycpattern_check_entail_wit_2_3.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_2_4 : p154_cycpattern_check_entail_wit_2_4.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_1 : p154_cycpattern_check_return_wit_1.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_2 : p154_cycpattern_check_return_wit_2.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_3 : p154_cycpattern_check_return_wit_3.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_4 : p154_cycpattern_check_return_wit_4.
Proof. solve_manual. Qed.

Lemma proof_of_p154_cycpattern_check_partial_solve_wit_2_pure : p154_cycpattern_check_partial_solve_wit_2_pure.
Proof. solve_manual. Qed.
