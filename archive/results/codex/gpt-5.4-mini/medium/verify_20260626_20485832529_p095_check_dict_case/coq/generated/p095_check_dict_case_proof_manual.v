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
From SimpleC.EE.CAV.verify_20260626_20485832529_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260626_20485832529_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.

Lemma proof_of_check_dict_case_safety_wit_39 : check_dict_case_safety_wit_39.
Admitted.

Lemma proof_of_check_dict_case_safety_wit_40 : check_dict_case_safety_wit_40.
Admitted.

Lemma proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Proof.
  pre_process_default; unfold scan_state_z, rows_well_formed_z in *; try entailer!; try cancel; try lia.
  eapply problem_95_spec_z_empty; eauto.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  apply scan_state_z_initial.
Qed.

Lemma proof_of_check_dict_case_entail_wit_3 : check_dict_case_entail_wit_3.
Admitted.

Lemma proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5 : check_dict_case_entail_wit_5.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  pose proof (PreH6 k (conj PreH1 PreH2)) as Hrow.
  destruct Hrow as [[Hrow_pos Hrow_le] Hrow_last].
  exact Hrow_pos.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_1 : check_dict_case_entail_wit_6_1.
Admitted.

Lemma proof_of_check_dict_case_entail_wit_6_2 : check_dict_case_entail_wit_6_2.
Admitted.

Lemma proof_of_check_dict_case_entail_wit_7 : check_dict_case_entail_wit_7.
Admitted.

Lemma proof_of_check_dict_case_return_wit_1 : check_dict_case_return_wit_1.
Admitted.

Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Admitted.

Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Admitted.

Lemma proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4.
Admitted.

Lemma proof_of_check_dict_case_return_wit_5 : check_dict_case_return_wit_5.
Admitted.

Lemma proof_of_check_dict_case_return_wit_6 : check_dict_case_return_wit_6.
Admitted.
