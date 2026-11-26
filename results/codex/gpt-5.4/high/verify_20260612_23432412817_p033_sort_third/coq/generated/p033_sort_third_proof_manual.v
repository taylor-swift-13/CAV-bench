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
From SimpleC.EE.CAV.verify_20260612_23432412817_p033_sort_third Require Import p033_sort_third_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p033_sort_third.
Local Open Scope sac.

Lemma proof_of_p033_sort_third_safety_wit_7 : p033_sort_third_safety_wit_7.
Proof.
  pre_process.
  entailer!.
  subst i third_size.
  clear H10 H11 H5 H6 H7 H8.
  assert ((l_size_pre + 2) ÷ 3 = (l_size_pre + 2) / 3) as Hquot.
  {
    rewrite Z.quot_div by lia.
    assert (Z.sgn (l_size_pre + 2) = 1) as -> by (apply Z.sgn_pos; lia).
    assert (Z.sgn 3 = 1) as -> by reflexivity.
    rewrite Z.abs_eq by lia.
    rewrite Z.abs_eq by lia.
    lia.
  }
  assert (((l_size_pre + 2) / 3) * 3 <= l_size_pre + 2) as Hbound.
  {
    replace (((l_size_pre + 2) / 3) * 3) with (3 * ((l_size_pre + 2) / 3)) by lia.
    pose proof (Z_div_mod_eq_full (l_size_pre + 2) 3) as Hdiv.
    assert (0 <= (l_size_pre + 2) mod 3) as Hmod by (apply Z.mod_pos_bound; lia).
    lia.
  }
  rewrite Hquot.
  eapply Z.le_trans with (m := l_size_pre + 2).
  2: lia.
  exact Hbound.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_1 : p033_sort_third_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p033_sort_third_entail_wit_2 : p033_sort_third_entail_wit_2.
Proof. Admitted.

Lemma proof_of_p033_sort_third_entail_wit_3 : p033_sort_third_entail_wit_3.
Proof.
  pre_process.
  subst i.
  cancel.
  entailer!.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_4 : p033_sort_third_entail_wit_4.
Proof. Admitted.

Lemma proof_of_p033_sort_third_entail_wit_5_1 : p033_sort_third_entail_wit_5_1.
Proof. Admitted.

Lemma proof_of_p033_sort_third_entail_wit_5_2 : p033_sort_third_entail_wit_5_2.
Proof. Admitted.

Lemma proof_of_p033_sort_third_entail_wit_5_3 : p033_sort_third_entail_wit_5_3.
Proof. Admitted.

Lemma proof_of_p033_sort_third_entail_wit_5_4 : p033_sort_third_entail_wit_5_4.
Proof. Admitted.

Lemma proof_of_p033_sort_third_entail_wit_5_5 : p033_sort_third_entail_wit_5_5.
Proof. Admitted.

Lemma proof_of_p033_sort_third_return_wit_1 : p033_sort_third_return_wit_1.
Proof. Admitted.

Lemma proof_of_p033_sort_third_return_wit_2 : p033_sort_third_return_wit_2.
Proof. Admitted.

Lemma proof_of_p033_sort_third_return_wit_3 : p033_sort_third_return_wit_3.
Proof. Admitted.

Lemma proof_of_p033_sort_third_return_wit_4 : p033_sort_third_return_wit_4.
Proof. Admitted.

Lemma proof_of_p033_sort_third_return_wit_5 : p033_sort_third_return_wit_5.
Proof. Admitted.

Lemma proof_of_p033_sort_third_return_wit_6 : p033_sort_third_return_wit_6.
Proof. Admitted.

Lemma proof_of_p033_sort_third_return_wit_7 : p033_sort_third_return_wit_7.
Proof. Admitted.

Lemma proof_of_p033_sort_third_return_wit_8 : p033_sort_third_return_wit_8.
Proof. Admitted.

Lemma proof_of_p033_sort_third_return_wit_9 : p033_sort_third_return_wit_9.
Proof. Admitted.
