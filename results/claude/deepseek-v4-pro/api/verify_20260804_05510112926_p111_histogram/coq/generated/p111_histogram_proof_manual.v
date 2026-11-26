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
From SimpleC.EE.CAV.verify_20260804_05510112926_p111_histogram Require Import p111_histogram_goal.
From SimpleC.EE.CAV.verify_20260804_05510112926_p111_histogram Require Import p111_histogram_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p111_histogram.
Local Open Scope sac.

Lemma proof_of_histogram_safety_wit_15 : histogram_safety_wit_15.
Proof.
  unfold histogram_safety_wit_15.
  pre_process.
  unfold problem_111_scan_state_z in PreH13.
  destruct PreH13 as [Hcounts [Hmax Hbound]].
  assert (Hchar_bound : 0 <= Znth i (c_string input) 0 < 256) by lia.
  specialize (Hbound (Znth i (c_string input) 0) Hchar_bound).
  assert (Hcount_ge_0 : 0 <= Znth (Znth i (c_string input) 0) counts 0) by lia.
  assert (Hcount_le_i : Znth (Znth i (c_string input) 0) counts 0 <= i) by lia.
  assert (Hslen_lt_max : string_length input < INT_MAX) by lia.
  entailer!.
Qed.

Lemma proof_of_histogram_entail_wit_1 : histogram_entail_wit_1.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_2 : histogram_entail_wit_2.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_3 : histogram_entail_wit_3.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_4_1 : histogram_entail_wit_4_1.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_4_2 : histogram_entail_wit_4_2.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_4_3 : histogram_entail_wit_4_3.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_4_4 : histogram_entail_wit_4_4.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_4_5 : histogram_entail_wit_4_5.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_5 : histogram_entail_wit_5.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_6_1 : histogram_entail_wit_6_1.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_6_2 : histogram_entail_wit_6_2.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_6_3 : histogram_entail_wit_6_3.
Proof. Admitted.

Lemma proof_of_histogram_return_wit_1 : histogram_return_wit_1.
Proof. Admitted.