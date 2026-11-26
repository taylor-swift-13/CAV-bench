Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_02270715645_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_safety_wit_12 : p155_even_odd_count_safety_wit_12.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - dump_pre_spatial.
    unfold p155_even_odd_count.digit_count_state in H7.
    destruct H7 as [Hw [Hn2 [Hn1 [fuel [Hfuel [Hcount Hbound]]]]]].
    pose proof (Zlength_nonneg (p155_even_odd_count.c_digits_fuel fuel w)) as Hlen.
    assert (Hn1le : n1 <= n2 + n1 + Zlength (p155_even_odd_count.c_digits_fuel fuel w)) by lia.
    assert (Hn1bound : n1 <= Zabs num_pre + 1).
    { eapply Z.le_trans; [exact Hn1le | exact Hbound]. }
    lia.
  - dump_pre_spatial.
    unfold p155_even_odd_count.digit_count_state in H7.
    destruct H7 as [Hw [Hn2 [Hn1 [fuel [Hfuel [Hcount Hbound]]]]]].
    pose proof (Zlength_nonneg (p155_even_odd_count.c_digits_fuel fuel w)) as Hlen.
    assert (Hn1le : n1 <= n2 + n1 + Zlength (p155_even_odd_count.c_digits_fuel fuel w)) by lia.
    assert (Hn1bound : n1 <= Zabs num_pre + 1).
    { eapply Z.le_trans; [exact Hn1le | exact Hbound]. }
    lia.
Qed.

Lemma proof_of_p155_even_odd_count_safety_wit_14 : p155_even_odd_count_safety_wit_14.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - dump_pre_spatial.
    unfold p155_even_odd_count.digit_count_state in H7.
    destruct H7 as [Hw [Hn2 [Hn1 [fuel [Hfuel [Hcount Hbound]]]]]].
    pose proof (Zlength_nonneg (p155_even_odd_count.c_digits_fuel fuel w)) as Hlen.
    assert (Hn1le : n1 <= n2 + n1 + Zlength (p155_even_odd_count.c_digits_fuel fuel w)) by lia.
    assert (Hn1bound : n1 <= Zabs num_pre + 1).
    { eapply Z.le_trans; [exact Hn1le | exact Hbound]. }
    lia.
  - dump_pre_spatial.
    unfold p155_even_odd_count.digit_count_state in H7.
    destruct H7 as [Hw [Hn2 [Hn1 [fuel [Hfuel [Hcount Hbound]]]]]].
    pose proof (Zlength_nonneg (p155_even_odd_count.c_digits_fuel fuel w)) as Hlen.
    assert (Hn1le : n1 <= n2 + n1 + Zlength (p155_even_odd_count.c_digits_fuel fuel w)) by lia.
    assert (Hn1bound : n1 <= Zabs num_pre + 1).
    { eapply Z.le_trans; [exact Hn1le | exact Hbound]. }
    lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2_1 : p155_even_odd_count_entail_wit_2_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2_2 : p155_even_odd_count_entail_wit_2_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  pre_process.
Qed.
