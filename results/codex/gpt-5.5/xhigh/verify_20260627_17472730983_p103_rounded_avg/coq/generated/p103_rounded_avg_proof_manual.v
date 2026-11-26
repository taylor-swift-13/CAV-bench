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
From SimpleC.EE.CAV.verify_20260627_17472730983_p103_rounded_avg Require Import p103_rounded_avg_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p103_rounded_avg.
Local Open Scope sac.

Lemma proof_of_p103_rounded_avg_safety_wit_28 : p103_rounded_avg_safety_wit_28.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    set (r := num % 2).
    assert (0 <= r < 2) by (subst r; apply Z.rem_bound_pos; lia).
    lia.
  - dump_pre_spatial.
    set (r := num % 2).
    assert (0 <= r < 2) by (subst r; apply Z.rem_bound_pos; lia).
    lia.
Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_1 : p103_rounded_avg_entail_wit_1.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_2 : p103_rounded_avg_entail_wit_2.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_3 : p103_rounded_avg_entail_wit_3.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_4 : p103_rounded_avg_entail_wit_4.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_5 : p103_rounded_avg_entail_wit_5.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_6 : p103_rounded_avg_entail_wit_6.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_7 : p103_rounded_avg_entail_wit_7.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_8 : p103_rounded_avg_entail_wit_8.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_9 : p103_rounded_avg_entail_wit_9.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_entail_wit_10 : p103_rounded_avg_entail_wit_10.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_return_wit_1 : p103_rounded_avg_return_wit_1.
Proof. pre_process. Qed. 

Lemma proof_of_p103_rounded_avg_return_wit_2 : p103_rounded_avg_return_wit_2.
Proof. pre_process. Qed. 
