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
From SimpleC.EE.CAV.proof_20260706_02125112731_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.proof_20260706_02125112731_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import coins_31.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4_split_goal_1 : is_prime_safety_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_safety_wit_4_split_goal_2 : is_prime_safety_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof.
  right.
  pre_process.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_1 : is_prime_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_entail_wit_2_split_goal_2 : is_prime_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_is_prime_entail_wit_2_split_goal_3 : is_prime_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  - assert (Hi_not : i <> 46340).
    {
      intro Hi.
      subst i.
      replace (46340 * 46340)%Z with 2147395600%Z in PreH2 by lia.
      assert (n_pre = 2147395600)%Z by lia.
      subst n_pre.
      vm_compute in PreH1.
      contradiction.
    }
    lia.
  - destruct (Z.eq_dec i 2) as [Hi | Hi].
    + subst i.
      exact PreH1.
    + apply PreH6.
      lia.
  - replace (i + 1 - 1)%Z with i by lia.
    exact PreH1.
Qed.

Lemma proof_of_is_prime_return_wit_1_split_goal_1 : is_prime_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  unfold problem_31_spec_z.
  destruct (Z.eq_dec 1 1) as [_ | Hneq]; [| contradiction].
  split; [lia |].
  intros d Hd Hdd Hmod.
  assert (d < i \/ d >= i) by lia.
  destruct H as [Hdlt | Hdge].
  - pose proof (PreH5 d ltac:(lia)) as Hrem.
    rewrite (Z.rem_mod_nonneg n_pre d) in Hrem by lia.
    exact (Hrem Hmod).
  - nia.
Qed.

Lemma proof_of_is_prime_return_wit_2_split_goal_1 : is_prime_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  unfold problem_31_spec_z.
  destruct (Z.eq_dec 0 1) as [Hz | _]; [lia |].
  destruct (Z.eq_dec 0 0) as [_ | Hz]; [| contradiction].
  right.
  exists i.
  repeat split; try lia.
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  exact PreH1.
Qed.

Lemma proof_of_is_prime_return_wit_3_split_goal_1 : is_prime_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  right.
  pre_process.
  entailer!.
  unfold problem_31_spec_z.
  destruct (Z.eq_dec 0 1) as [Hz | _]; [lia |].
  destruct (Z.eq_dec 0 0) as [_ | Hz]; [| contradiction].
  left.
  exact PreH1.
Qed.
