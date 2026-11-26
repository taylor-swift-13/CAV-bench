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
From SimpleC.EE.CAV.verify_20260609_142332v_p060_sum_to_n Require Import p060_sum_to_n_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p060_sum_to_n_safety_wit_3 : p060_sum_to_n_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  - rewrite H2.
    assert (0 <= (i - 1) * i ÷ 2) by (apply Z.quot_pos; nia).
    nia.
  - assert (Hsum : ret + i = (i * (i + 1)) ÷ 2).
    { rewrite H2.
      symmetry.
      replace (i * (i + 1) ÷ 2) with (((i - 1) * i + i * 2) ÷ 2).
      2:{ replace ((i - 1) * i + i * 2) with (i * (i + 1)) by nia.
          reflexivity. }
      rewrite Z.quot_add; [reflexivity | lia | nia].
    }
    rewrite Hsum.
    eapply Z.le_trans.
    2: exact H4.
    apply Z.quot_le_mono; [lia | nia].
Qed.

Lemma proof_of_p060_sum_to_n_safety_wit_4 : p060_sum_to_n_safety_wit_4.
Proof.
  pre_process.
  entailer!.
  assert (Hup : i * (i + 1) ÷ 2 <= INT_MAX).
  { eapply Z.le_trans.
    2: exact H4.
    apply Z.quot_le_mono; [lia | nia].
  }
  destruct (Z.eq_dec i 1).
  - subst i. nia.
  - assert (2 <= i) by nia.
    apply (Z.le_trans _ (i * (i + 1) ÷ 2) _).
    + apply Z.quot_le_lower_bound; nia.
    + exact Hup.
Qed.

Lemma proof_of_p060_sum_to_n_entail_wit_1 : p060_sum_to_n_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p060_sum_to_n_entail_wit_2 : p060_sum_to_n_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  all: try nia.
  assert (Hsum : ret + i = (i * (i + 1)) ÷ 2).
  { rewrite H2.
    symmetry.
    replace (i * (i + 1) ÷ 2) with (((i - 1) * i + i * 2) ÷ 2).
    2:{ replace ((i - 1) * i + i * 2) with (i * (i + 1)) by nia.
        reflexivity. }
    rewrite Z.quot_add; [reflexivity | lia | nia].
  }
  rewrite Hsum.
  replace (((i + 1) - 1) * (i + 1)) with (i * (i + 1)) by nia.
  reflexivity.
Qed.

Lemma proof_of_p060_sum_to_n_return_wit_1 : p060_sum_to_n_return_wit_1.
Proof.
  pre_process.
  entailer!.
  rewrite H2.
  assert (i = n_pre + 1) by nia.
  subst i.
  replace ((n_pre + 1 - 1) * (n_pre + 1)) with (n_pre * (n_pre + 1)) by nia.
  reflexivity.
Qed.
