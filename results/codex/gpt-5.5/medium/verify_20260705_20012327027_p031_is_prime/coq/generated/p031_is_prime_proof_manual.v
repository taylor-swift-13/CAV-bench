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
From SimpleC.EE.CAV.verify_20260705_20012327027_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260705_20012327027_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import SimpleC.EE.CAV.verify_20260705_20012327027_p031_is_prime.p031_is_prime_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  - intros k Hk.
    assert (k < i \/ k = i) by lia.
    destruct H as [Hlt | Heq].
    + apply PreH6. lia.
    + subst k. exact PreH1.
  - assert (i < 46340).
    {
      destruct (Z_lt_ge_dec i 46340) as [Hlt | Hge]; [exact Hlt|].
      assert (i = 46340) by lia.
      subst i.
      assert (n_pre = 46340 * 46340) by nia.
      subst n_pre.
      rewrite Z.rem_mul in PreH1 by lia.
      exfalso. apply PreH1. reflexivity.
    }
    lia.
Qed.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  pre_process.
  entailer!.
  apply problem_31_spec_z_prime with (i := i); try lia.
  intros k Hk Hmod.
  specialize (PreH5 k Hk).
  rewrite Z.rem_mod_nonneg in PreH5 by lia.
  contradiction.
Qed.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  pre_process.
  entailer!.
  apply problem_31_spec_z_composite with (i := i); try lia.
  rewrite <- Z.rem_mod_nonneg by lia.
  exact PreH1.
Qed.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  pre_process.
  entailer!.
  apply problem_31_spec_z_small_not_prime; lia.
Qed.
