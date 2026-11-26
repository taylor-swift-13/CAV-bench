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
From SimpleC.EE.CAV.verify_20260705_19343417634_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260705_19343417634_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260705_19343417634_p024_largest_divisor.coins_24.
Local Open Scope sac.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  - intros k Hk.
    assert (k < i \/ k = i) as [Hlt | ->] by lia.
    + apply PreH5; lia.
    + exact PreH1.
  - assert (i < 46340).
    { destruct (Z.eq_dec i 46340) as [-> | Hneq]; [| lia].
      assert (n_pre = 46340 * 46340) by nia.
      subst n_pre.
      vm_compute in PreH1.
      contradiction.
    }
    lia.
Qed.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  pre_process.
  entailer!.
  eapply (problem_24_spec_z_one_after_search n_pre i); eauto; try lia.
Qed.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  pre_process.
  entailer!.
  eapply (problem_24_spec_z_quotient_after_factor n_pre i); eauto; try lia.
Qed.
