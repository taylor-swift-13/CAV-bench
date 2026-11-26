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
Require Import p161_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p161_solve.
Local Open Scope sac.

Lemma proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Proof.
  pre_process.
  rewrite H1.
  split_pure_spatial.
  - cancel.
  - simpl.
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_4_1 : p161_solve_entail_wit_4_1.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_4_2 : p161_solve_entail_wit_4_2.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_4_3 : p161_solve_entail_wit_4_3.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_4_4 : p161_solve_entail_wit_4_4.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_4_5 : p161_solve_entail_wit_4_5.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_5 : p161_solve_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_6 : p161_solve_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p161_solve_return_wit_2 : p161_solve_return_wit_2.
Proof. Admitted. 
