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
From SimpleC.EE.CAV.verify_20260718_121441v_p006_parse_nested_parens Require Import p006_parse_nested_parens_goal.
From SimpleC.EE.CAV.verify_20260718_121441v_p006_parse_nested_parens Require Import p006_parse_nested_parens_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p006_parse_nested_parens.
Local Open Scope sac.

Lemma proof_of_p006_parse_nested_parens_safety_wit_19_split_goal_1 : p006_parse_nested_parens_safety_wit_19_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_p006_parse_nested_parens_safety_wit_19_split_goal_2 : p006_parse_nested_parens_safety_wit_19_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_p006_parse_nested_parens_safety_wit_19 : p006_parse_nested_parens_safety_wit_19.
Proof.
  left.
  pre_process.
  split_pures; entailer!; nia.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_split_goal_1 : p006_parse_nested_parens_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_split_goal_2 : p006_parse_nested_parens_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  nia.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_split_goal_3 : p006_parse_nested_parens_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  entailer!.
  nia.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_split_goal_spatial : p006_parse_nested_parens_entail_wit_2_split_goal_spatial.
Proof.
  pre_process.
  subst retval.
  cancel (CharArray.full paren_string (n + 1) (app s (cons 0 nil))).
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2 : p006_parse_nested_parens_entail_wit_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - subst retval.
    cancel (CharArray.full paren_string (n + 1) (app s (cons 0 nil))).
  - split_pures; entailer!.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + nia.
    + nia.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_3 : p006_parse_nested_parens_entail_wit_3.
Proof.
  right.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval len).
  rewrite (IntArray.seg_empty retval 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval 0 len).
    cancel (CharArray.full paren_string (len + 1) (app s (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. nia.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_1 : p006_parse_nested_parens_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_2 : p006_parse_nested_parens_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_3 : p006_parse_nested_parens_entail_wit_6_3.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_4 : p006_parse_nested_parens_entail_wit_6_4.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_5 : p006_parse_nested_parens_entail_wit_6_5.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_6 : p006_parse_nested_parens_entail_wit_6_6.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_7 : p006_parse_nested_parens_entail_wit_6_7.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_8 : p006_parse_nested_parens_entail_wit_6_8.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_9 : p006_parse_nested_parens_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_10_1 : p006_parse_nested_parens_entail_wit_10_1.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_10_2 : p006_parse_nested_parens_entail_wit_10_2.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_return_wit_1 : p006_parse_nested_parens_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_return_wit_2 : p006_parse_nested_parens_return_wit_2.
Proof. Admitted. 

Lemma proof_of_p006_parse_nested_parens_partial_solve_wit_2_pure_split_goal_1 : p006_parse_nested_parens_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
  entailer!.
  nia.
Qed.

Lemma proof_of_p006_parse_nested_parens_partial_solve_wit_2_pure_split_goal_2 : p006_parse_nested_parens_partial_solve_wit_2_pure_split_goal_2.
Proof.
  pre_process.
  entailer!.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_p006_parse_nested_parens_partial_solve_wit_2_pure : p006_parse_nested_parens_partial_solve_wit_2_pure.
Proof.
  right.
  pre_process.
  split_pures; entailer!.
  - nia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.
