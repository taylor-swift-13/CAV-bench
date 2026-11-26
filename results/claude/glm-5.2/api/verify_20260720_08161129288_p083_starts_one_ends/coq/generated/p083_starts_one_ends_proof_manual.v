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
From SimpleC.EE.CAV.verify_20260720_08161129288_p083_starts_one_ends Require Import p083_starts_one_ends_goal.
From SimpleC.EE.CAV.verify_20260720_08161129288_p083_starts_one_ends Require Import p083_starts_one_ends_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Local Open Scope sac.

Lemma proof_of_starts_one_ends_safety_wit_8_split_goal_1 : starts_one_ends_safety_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_starts_one_ends_safety_wit_8_split_goal_2 : starts_one_ends_safety_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_starts_one_ends_safety_wit_8 : starts_one_ends_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hpow : Z.pow 10 (i - 2) <= 1000000).
    { replace 1000000 with (Z.pow 10 6) by reflexivity.
      apply Z.pow_le_mono_r; lia. }
    nia.
  - dump_pre_spatial.
    assert (Hpow : 1 <= Z.pow 10 (i - 2)).
    { replace 1 with (Z.pow 10 0) by reflexivity.
      apply Z.pow_le_mono_r; lia. }
    nia.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_1_split_goal_1 : starts_one_ends_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_starts_one_ends_entail_wit_1 : starts_one_ends_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_2_split_goal_1 : starts_one_ends_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_starts_one_ends_entail_wit_2 : starts_one_ends_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  assert (Hsucc : Z.pow 10 (i - 2) * 10 = Z.pow 10 (i - 1)).
  { rewrite Z.mul_comm.
    replace (i - 1) with (Z.succ (i - 2)) by lia.
    symmetry. apply Z.pow_succ_r; lia. }
  replace ((i + 1) - 2) with (i - 1) by lia.
  rewrite PreH5.
  rewrite <- (Z.mul_assoc 18 (Z.pow 10 (i - 2)) 10).
  rewrite Hsucc.
  reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1_split_goal_1 : starts_one_ends_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_starts_one_ends_return_wit_1 : starts_one_ends_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_83_spec_z, problem_83_spec.
  intro Hpos.
  assert (Hin : i = n_pre) by lia.
  assert (Hn2 : 2 <= n_pre) by lia.
  rewrite Hin in PreH5.
  right.
  split.
  + lia.
  + assert (Hpow : 0 <= Z.pow 10 (n_pre - 2)) by (apply Z.pow_nonneg; lia).
    assert (H18 : 0 <= 18) by lia.
    assert (H10 : 0 <= 10) by lia.
    assert (Hge : 0 <= n_pre - 2) by lia.
    rewrite PreH5.
    rewrite (Z2Nat.inj_mul 18 (Z.pow 10 (n_pre - 2)) H18 Hpow).
    rewrite (Z2Nat.inj_pow 10 (n_pre - 2) H10 Hge).
    rewrite Z2Nat.inj_sub by lia.
    simpl. reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2_split_goal_1 : starts_one_ends_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_starts_one_ends_return_wit_2 : starts_one_ends_return_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_83_spec_z, problem_83_spec.
  rewrite PreH1.
  simpl.
  intro; left; split; reflexivity.
Qed.
