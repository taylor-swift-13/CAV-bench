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
From SimpleC.EE.CAV.verify_20260708_20442520662_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Local Open Scope sac.

Lemma proof_of_p123_get_odd_collatz_safety_wit_12 : p123_get_odd_collatz_safety_wit_12.
Proof. pre_process. unfold problem_123_pre in H1. destruct H1 as [Hn_range Hcollatz_safe]. specialize (Hcollatz_safe n output_l). unfold collatz_step_safe in Hcollatz_safe. specialize (Hcollatz_safe H2). destruct Hcollatz_safe as [Hn_bound [H3n1_bound [Hlen_bound Heven_bound]]]. split_pures. split_pure_spatial. - dump_pre_spatial. lia. - dump_pre_spatial. lia. Qed.

Lemma proof_of_p123_get_odd_collatz_safety_wit_13 : p123_get_odd_collatz_safety_wit_13.
Proof. pre_process. unfold problem_123_pre in H1. destruct H1 as [Hn_range Hcollatz_safe]. specialize (Hcollatz_safe n output_l). unfold collatz_step_safe in Hcollatz_safe. specialize (Hcollatz_safe H2). destruct Hcollatz_safe as [Hn_bound [H3n1_bound [Hlen_bound Heven_bound]]]. split_pures. split_pure_spatial. - dump_pre_spatial. lia. - dump_pre_spatial. lia. Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof. pre_process. Admitted.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2 : p123_get_odd_collatz_entail_wit_2.
Proof. pre_process. Admitted.

Lemma proof_of_p123_get_odd_collatz_entail_wit_3_1 : p123_get_odd_collatz_entail_wit_3_1.
Proof. pre_process. Admitted.

Lemma proof_of_p123_get_odd_collatz_entail_wit_3_2 : p123_get_odd_collatz_entail_wit_3_2.
Proof. pre_process. Admitted.

Lemma proof_of_p123_get_odd_collatz_entail_wit_4 : p123_get_odd_collatz_entail_wit_4.
Proof. pre_process. Admitted.

Lemma proof_of_p123_get_odd_collatz_entail_wit_5 : p123_get_odd_collatz_entail_wit_5.
Proof. Admitted.

Lemma proof_of_p123_get_odd_collatz_return_wit_1 : p123_get_odd_collatz_return_wit_1.
Proof. pre_process. Admitted.

Lemma proof_of_p123_get_odd_collatz_partial_solve_wit_5_pure : p123_get_odd_collatz_partial_solve_wit_5_pure.
Proof. pre_process. Admitted.
