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
From SimpleC.EE.CAV.verify_20260706_15562721431_p112_reverse_delete Require Import p112_reverse_delete_goal.
From SimpleC.EE.CAV.verify_20260706_15562721431_p112_reverse_delete Require Import p112_reverse_delete_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import coins_112.
Local Open Scope sac.

(* === Safety witnesses === *)

Ltac safety_solve :=
  pre_process;
  unfold filter_prefix_state_112, string_length in *;
  dump_pre_spatial;
  subst;
  match goal with
  | [ H : Zlength ?s_l + ?two < INT_MAX, H2 : Zlength ?c_l < INT_MAX |- _ ] =>
    pose proof (sublist_0_zlength s_l) as Hsub;
    rewrite Hsub in *;
    pose proof (delete_chars_z_length_le s_l c_l) as Hklen;
    pose proof (Zlength_nonneg_112 (delete_chars_z s_l c_l)) as Hk0;
    assert (0 <= Zlength (delete_chars_z s_l c_l) / 2) by (apply Z.div_pos; [exact Hk0 | lia]);
    assert (Zlength (delete_chars_z s_l c_l) / 2 <= Zlength (delete_chars_z s_l c_l)) by (apply Z.div_le_upper_bound; [lia | nia])
  end;
  try split_pures; lia.

Lemma proof_of_reverse_delete_safety_wit_20_split_goal_1 : reverse_delete_safety_wit_20_split_goal_1.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_20_split_goal_2 : reverse_delete_safety_wit_20_split_goal_2.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_20 : reverse_delete_safety_wit_20.
Proof. Left; safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_1 : reverse_delete_safety_wit_21_split_goal_1.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_2 : reverse_delete_safety_wit_21_split_goal_2.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_21 : reverse_delete_safety_wit_21.
Proof. Left; safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_1 : reverse_delete_safety_wit_22_split_goal_1.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_2 : reverse_delete_safety_wit_22_split_goal_2.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_22 : reverse_delete_safety_wit_22.
Proof. Left; safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_1 : reverse_delete_safety_wit_23_split_goal_1.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_2 : reverse_delete_safety_wit_23_split_goal_2.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_23 : reverse_delete_safety_wit_23.
Proof. Left; safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_1 : reverse_delete_safety_wit_28_split_goal_1.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_2 : reverse_delete_safety_wit_28_split_goal_2.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_28 : reverse_delete_safety_wit_28.
Proof. Left; safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_1 : reverse_delete_safety_wit_29_split_goal_1.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_2 : reverse_delete_safety_wit_29_split_goal_2.
Proof. safety_solve. Qed.

Lemma proof_of_reverse_delete_safety_wit_29 : reverse_delete_safety_wit_29.
Proof. Left; safety_solve. Qed.

(* === Remaining witnesses - to be filled === *)

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_1 : reverse_delete_entail_wit_1_split_goal_1.
Proof. pre_process. dump_pre_spatial. unfold filter_prefix_state_112, sublist, string_length.
  replace (Z.to_nat 0) with 0%nat by reflexivity. simpl. unfold delete_chars_z. reflexivity. Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_2 : reverse_delete_entail_wit_1_split_goal_2.
Proof. pre_process. dump_pre_spatial. reflexivity. Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_3 : reverse_delete_entail_wit_1_split_goal_3.
Proof. pre_process. dump_pre_spatial. unfold string_length in *. pose proof (string_length_nonneg s_l). lia. Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_spatial : reverse_delete_entail_wit_1_split_goal_spatial.
Proof. pre_process. entailer!. Qed.

Lemma proof_of_reverse_delete_entail_wit_1 : reverse_delete_entail_wit_1.
Proof. Left. pre_process. Exists (@nil Z).
  split_pure_spatial.
  - split_pures.
    + dump_pre_spatial. unfold filter_prefix_state_112, sublist, string_length.
      replace (Z.to_nat 0) with 0%nat by reflexivity. simpl. unfold delete_chars_z. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold string_length in *. pose proof (string_length_nonneg s_l). lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold string_length in *. pose proof (string_length_nonneg s_l). lia.
    + assumption.
    + assumption.
    + assumption.
    + unfold string_length in *. pose proof (string_length_nonneg s_l). lia.
    + assumption.
    + assumption.
    + assumption.
    + unfold filter_prefix_state_112, sublist, string_length.
      replace (Z.to_nat 0) with 0%nat by reflexivity. simpl. unfold delete_chars_z. reflexivity.
  - entailer!.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_1 : reverse_delete_entail_wit_2_split_goal_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_2_split_goal_2 : reverse_delete_entail_wit_2_split_goal_2.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_2_split_goal_3 : reverse_delete_entail_wit_2_split_goal_3.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_2_split_goal_4 : reverse_delete_entail_wit_2_split_goal_4.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_2_split_goal_spatial : reverse_delete_entail_wit_2_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_2 : reverse_delete_entail_wit_2.
Proof. Admitted.

Lemma proof_of_reverse_delete_entail_wit_3_split_goal_1 : reverse_delete_entail_wit_3_split_goal_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_3_split_goal_2 : reverse_delete_entail_wit_3_split_goal_2.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_3_split_goal_3 : reverse_delete_entail_wit_3_split_goal_3.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_3_split_goal_spatial : reverse_delete_entail_wit_3_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_3 : reverse_delete_entail_wit_3.
Proof. Admitted.

Lemma proof_of_reverse_delete_entail_wit_5 : reverse_delete_entail_wit_5.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_6 : reverse_delete_entail_wit_6.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_7_1 : reverse_delete_entail_wit_7_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_7_2 : reverse_delete_entail_wit_7_2.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_8_1 : reverse_delete_entail_wit_8_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_8_2 : reverse_delete_entail_wit_8_2.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_8_3 : reverse_delete_entail_wit_8_3.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_8_4 : reverse_delete_entail_wit_8_4.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_13_1 : reverse_delete_entail_wit_13_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_entail_wit_13_2 : reverse_delete_entail_wit_13_2.
Proof. Admitted.

Lemma proof_of_reverse_delete_return_wit_1_split_goal_1 : reverse_delete_return_wit_1_split_goal_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_return_wit_1_split_goal_spatial : reverse_delete_return_wit_1_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_reverse_delete_return_wit_1 : reverse_delete_return_wit_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_return_wit_2_split_goal_1 : reverse_delete_return_wit_2_split_goal_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_return_wit_2_split_goal_spatial : reverse_delete_return_wit_2_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_reverse_delete_return_wit_2 : reverse_delete_return_wit_2.
Proof. Admitted.

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure_split_goal_1 : reverse_delete_partial_solve_wit_2_pure_split_goal_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_partial_solve_wit_2_pure : reverse_delete_partial_solve_wit_2_pure.
Proof. Admitted.
Lemma proof_of_reverse_delete_partial_solve_wit_5_pure_split_goal_1 : reverse_delete_partial_solve_wit_5_pure_split_goal_1.
Proof. Admitted.
Lemma proof_of_reverse_delete_partial_solve_wit_5_pure_split_goal_2 : reverse_delete_partial_solve_wit_5_pure_split_goal_2.
Proof. Admitted.
Lemma proof_of_reverse_delete_partial_solve_wit_5_pure : reverse_delete_partial_solve_wit_5_pure.
Proof. Admitted.
