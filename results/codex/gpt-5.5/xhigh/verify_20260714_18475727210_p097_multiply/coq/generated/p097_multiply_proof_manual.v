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
From SimpleC.EE.CAV.verify_20260714_18475727210_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.verify_20260714_18475727210_p097_multiply Require Import p097_multiply_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p097_multiply.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_multiply_safety_wit_1 : multiply_safety_wit_1.
Proof.
  pre_process.
  all: entailer!.
  all: subst.
  all: pose proof (Z.rem_bound_pos (Zabs a_pre) 10 ltac:(apply Zabs_pos) ltac:(lia)) as Ha.
  all: pose proof (Z.rem_bound_pos (Zabs b_pre) 10 ltac:(apply Zabs_pos) ltac:(lia)) as Hb.
  all: assert (0 <= (Zabs a_pre % 10) * (Zabs b_pre % 10))
    by (apply Z.mul_nonneg_nonneg; lia).
  all: assert ((Zabs a_pre % 10) * (Zabs b_pre % 10) <= 9 * 9)
    by (apply Z.mul_le_mono_nonneg; lia).
  - eapply Z.le_trans with (m := 0); [lia | exact H].
  - eapply Z.le_trans with (m := 9 * 9); [exact H0 | lia].
Qed.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  pre_process.
  all: entailer!.
  all: subst.
  all: unfold problem_97_spec.
  all: rewrite !Z.rem_mod_nonneg by (try apply Zabs_pos; lia).
  all: reflexivity.
Qed.
