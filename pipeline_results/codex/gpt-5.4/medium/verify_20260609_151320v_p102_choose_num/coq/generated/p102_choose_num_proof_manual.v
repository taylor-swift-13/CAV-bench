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
From SimpleC.EE.CAV.verify_20260609_151320v_p102_choose_num Require Import p102_choose_num_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p102_choose_num_return_wit_1 : p102_choose_num_return_wit_1.
Proof.
  unfold p102_choose_num_return_wit_1.
  intros.
  eapply derivable1_trans.
  2: apply derivable1_orp_intros1.
  entailer!.
  assert (Hrem_bounds : 0 <= Z.rem y_pre 2 < 2) by (apply Z.rem_bound_pos; lia).
  assert (Hrem_cases : Z.rem y_pre 2 = 0 \/ Z.rem y_pre 2 = 1) by lia.
  destruct Hrem_cases as [Heq | Heq].
  - exact Heq.
  - exfalso; apply H0; exact Heq.
Qed.

Lemma proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Proof.
  unfold p102_choose_num_return_wit_2.
  intros.
  eapply derivable1_trans.
  2: apply derivable1_orp_intros1.
  entailer!.
  assert (Hrem_bounds : 0 <= Z.rem y_pre 2 < 2) by (apply Z.rem_bound_pos; lia).
  assert (Hrem_cases : Z.rem y_pre 2 = 0 \/ Z.rem y_pre 2 = 1) by lia.
  destruct Hrem_cases as [Heq | Heq].
  - exact Heq.
  - exfalso; apply H; exact Heq.
Qed.

Lemma proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Proof.
  unfold p102_choose_num_return_wit_3.
  intros.
  eapply derivable1_trans.
  2: apply derivable1_orp_intros1.
  entailer!.
  pose proof (Z.quot_rem y_pre 2 ltac:(lia)) as Hy.
  rewrite H in Hy.
  rewrite Hy.
  replace (2 * (y_pre ÷ 2) + 1 - 1) with (2 * (y_pre ÷ 2)) by lia.
  replace (2 * (y_pre ÷ 2)) with ((y_pre ÷ 2) * 2) by lia.
  apply Z.rem_mul.
  lia.
Qed.

Lemma proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Proof.
  unfold p102_choose_num_return_wit_4.
  intros.
  eapply derivable1_trans.
  2: apply derivable1_orp_intros2.
  entailer!.
  intros k Hk.
  assert (k = y_pre) by lia.
  subst k.
  lia.
Qed.

Lemma proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.
Proof.
  unfold p102_choose_num_return_wit_5.
  intros.
  eapply derivable1_trans.
  2: apply derivable1_orp_intros2.
  entailer!.
Qed.
