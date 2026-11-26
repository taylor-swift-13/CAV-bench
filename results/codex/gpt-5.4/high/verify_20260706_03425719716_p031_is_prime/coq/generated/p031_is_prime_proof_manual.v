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
From SimpleC.EE.CAV.verify_20260706_03425719716_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260706_03425719716_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260706_03425719716_p031_is_prime.coins_31.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4_split_goal_1 : is_prime_safety_wit_4_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_safety_wit_4_split_goal_2 : is_prime_safety_wit_4_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_1 : is_prime_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  assert (n_pre % 2 <> 0) as Hmod2.
  {
    destruct (Z.eq_dec i 2) as [-> | Hneq].
    - exact PreH1.
    - apply (PreH6 2).
      lia.
  }
  replace ((i + 1) - 1) with i by lia.
  split.
  - exact Hmod2.
  - exact PreH1.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_2 : is_prime_entail_wit_2_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_3 : is_prime_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  assert (i < 46340) as Hlt.
  {
    destruct (Z.eq_dec i 46340) as [-> | Hneq].
    - assert (n_pre = 46340 * 46340) by lia.
      subst n_pre.
      rewrite Z.rem_mul in PreH1 by lia.
      contradiction.
    - lia.
  }
  entailer!.
Qed.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  right.
  pre_process.
  assert (n_pre % 2 <> 0) as Hrem2.
  {
    destruct (Z.eq_dec i 2) as [-> | Hneq].
    - exact PreH1.
    - apply (PreH6 2).
      lia.
  }
  assert (n_pre mod 2 <> 0) as Hmod2.
  {
    intro Hmod.
    apply Hrem2.
    rewrite Z.rem_mod_nonneg by lia.
    exact Hmod.
  }
  assert ((((i + 1) - 1) * ((i + 1) - 1)) <= n_pre) as Hsq.
  {
    replace ((i + 1) - 1) with i by lia.
    exact PreH2.
  }
  assert ((i + 1) <= 46340) as Hbound.
  {
    assert (i < 46340) as Hlt.
    {
      destruct (Z.eq_dec i 46340) as [-> | Hneq].
      - assert (n_pre = 46340 * 46340) by lia.
        subst n_pre.
        rewrite Z.rem_mul in PreH1 by lia.
        contradiction.
      - lia.
    }
    lia.
  }
  entailer!.
  replace ((i + 1) - 1) with i by lia.
  exact PreH1.
Qed.

Lemma proof_of_is_prime_return_wit_1_split_goal_1 : is_prime_return_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold problem_31_spec_z.
  entailer!.
  assert
    (HP :
      2 <= n_pre /\
      (forall d : Z, 2 <= d -> d * d <= n_pre -> Z.rem n_pre d <> 0)).
  {
    split.
    - lia.
    - intros d Hd Hsq.
      apply (PreH5 d).
      nia.
  }
  assert (Hone : 1 = 1) by reflexivity.
  tauto.
Qed.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  left.
  pre_process.
  unfold problem_31_spec_z.
  entailer!.
  assert
    (HP :
      2 <= n_pre /\
      (forall d : Z, 2 <= d -> d * d <= n_pre -> Z.rem n_pre d <> 0)).
  {
    split.
    - lia.
    - intros d Hd Hsq.
      apply (PreH5 d).
      nia.
  }
  assert (Hone : 1 = 1) by reflexivity.
  tauto.
Qed.

Lemma proof_of_is_prime_return_wit_2_split_goal_1 : is_prime_return_wit_2_split_goal_1.
Proof.
  pre_process.
  unfold problem_31_spec_z.
  entailer!.
  assert (Hnot : ~ (2 <= n_pre /\ (forall d : Z, 2 <= d -> d * d <= n_pre -> Z.rem n_pre d <> 0))).
  {
    intro Hspec.
    destruct Hspec as [_ Hnodiv].
    specialize (Hnodiv i PreH3 PreH2).
    contradiction.
  }
  assert (Hneq : 0 <> 1) by discriminate.
  tauto.
Qed.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  left.
  pre_process.
  unfold problem_31_spec_z.
  entailer!.
  assert (Hnot : ~ (2 <= n_pre /\ (forall d : Z, 2 <= d -> d * d <= n_pre -> Z.rem n_pre d <> 0))).
  {
    intro Hspec.
    destruct Hspec as [_ Hnodiv].
    specialize (Hnodiv i PreH3 PreH2).
    contradiction.
  }
  assert (Hneq : 0 <> 1) by discriminate.
  tauto.
Qed.

Lemma proof_of_is_prime_return_wit_3_split_goal_1 : is_prime_return_wit_3_split_goal_1.
Proof.
  pre_process.
  unfold problem_31_spec_z.
  entailer!.
Qed.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  left.
  pre_process.
  unfold problem_31_spec_z.
  entailer!.
Qed.
