Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260629_1112065045_p087_get_row Require Import p087_get_row_goal.
From SimpleC.EE.CAV.verify_20260629_1112065045_p087_get_row Require Import p087_get_row_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p087_get_row.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Ltac solve_pure_prefix :=
  unfold total_cells_prefix_87, prefix_state_87, scan_state_87,
    row_desc_after_87, scan_coords_87, problem_87_spec_z,
    problem_87_spec, get_row_impl in *;
  simpl in *;
  try rewrite firstn_all2 by lia;
  try rewrite firstn_all by lia;
  try rewrite Z2Nat.id by lia;
  try lia;
  try reflexivity.

Lemma proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Proof.
  left.
  pre_process_default.
  entailer!.
  pose proof (PreH12 i ltac:(lia)) as Hi.
  all: lia.
Qed.

Lemma proof_of_get_row_safety_wit_6 : get_row_safety_wit_6.
Proof.
  left.
  pre_process_default.
  entailer!.
  all: lia.
Qed.

Lemma proof_of_get_row_safety_wit_7 : get_row_safety_wit_7.
Proof.
  left.
  pre_process_default.
  entailer!.
  all: lia.
Qed.

Lemma proof_of_get_row_safety_wit_16 : get_row_safety_wit_16.
Proof.
  left.
  pre_process_default.
  entailer!.
  all: lia.
Qed.

Lemma proof_of_get_row_safety_wit_18 : get_row_safety_wit_18.
Proof.
  left.
  pre_process_default.
  entailer!.
  all: lia.
Qed.

Lemma proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  all: solve_pure_prefix.
Qed.

Lemma proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  all: solve_pure_prefix.
Qed.

Lemma proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Proof.
  right.
  pre_process_default.
  entailer!.
  all: solve_pure_prefix.
Qed.

Lemma proof_of_get_row_entail_wit_4 : get_row_entail_wit_4.
Proof.
  left.
  pre_process_default.
  Exists row_ptr, output_l_2.
  entailer!.
  all: try cancel; solve_pure_prefix.
Qed.

Lemma proof_of_get_row_entail_wit_5 : get_row_entail_wit_5.
Proof.
  left.
  pre_process_default.
  Exists row_ptr, output_l_2.
  entailer!.
  all: try cancel; solve_pure_prefix.
Qed.

Lemma proof_of_get_row_entail_wit_6_1 : get_row_entail_wit_6_1.
Proof.
  left.
  pre_process_default.
  Exists row_ptr, (app (app output_l_2 (cons i nil)) (cons j nil)).
  entailer!.
  all: try cancel; solve_pure_prefix.
Qed.

Lemma proof_of_get_row_entail_wit_6_2 : get_row_entail_wit_6_2.
Proof.
  left.
  pre_process_default.
  Exists row_ptr_2, output_l_2.
  entailer!.
  all: try cancel; solve_pure_prefix.
Qed.

Lemma proof_of_get_row_entail_wit_7 : get_row_entail_wit_7.
Proof.
  left.
  pre_process_default.
  Exists output_l_2.
  entailer!.
  all: try cancel; solve_pure_prefix.
Qed.

Lemma proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Proof.
  left.
  pre_process_default.
  Exists data_2, output_l_2, output_size_2, total_2.
  entailer!.
  all: try cancel; solve_pure_prefix.
Qed.

Lemma proof_of_get_row_partial_solve_wit_3_pure : get_row_partial_solve_wit_3_pure.
Proof.
  left.
  pre_process_default.
  entailer!.
  all: lia.
Qed.
