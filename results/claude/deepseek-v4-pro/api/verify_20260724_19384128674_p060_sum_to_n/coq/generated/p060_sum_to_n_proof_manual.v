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
From SimpleC.EE.CAV.verify_20260724_19384128674_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.verify_20260724_19384128674_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p060_sum_to_n.
Local Open Scope sac.

Lemma proof_of_sum_to_n_return_wit_1_split_goal_1 : sum_to_n_return_wit_1_split_goal_1.
Proof.
  unfold sum_to_n_return_wit_1_split_goal_1.
  intros n_pre PreH1 PreH2 PreH3.
  unfold problem_60_spec_z, problem_60_spec.
  assert (Hpre_pos : 0 <= n_pre) by lia.
  assert (Hprod_pos : 0 <= n_pre * (n_pre + 1)) by nia.
  (* n_pre * (n_pre + 1) is always even: product of consecutive integers *)
  assert (Hdiv2 : (2 | n_pre * (n_pre + 1))).
  {
    destruct (Z_mod_lt n_pre 2) as [Hr0 Hr1]; try lia.
    assert (Hr : n_pre mod 2 = 0 \/ n_pre mod 2 = 1) by lia.
    destruct Hr as [Hr0' | Hr1'].
    - apply Z.mod_divide in Hr0'; [|lia].
      destruct Hr0' as [k Hk].
      exists (k * (n_pre + 1)).
      nia.
    - assert (Hmod : (n_pre + 1) mod 2 = 0).
      { rewrite Z.add_mod by lia. rewrite Hr1'. reflexivity. }
      apply Z.mod_divide in Hmod; [|lia].
      destruct Hmod as [k Hk].
      exists (n_pre * k).
      nia.
  }
  apply Z.mod_divide in Hdiv2; [|lia].
  (* Hdiv2: (n_pre * (n_pre + 1)) mod 2 = 0 *)
  rewrite <- Z.rem_mod_nonneg in Hdiv2; [|nia|lia].
  (* Hdiv2: Z.rem (n_pre * (n_pre + 1)) 2 = 0 *)
  apply Z.quot_exact in Hdiv2; [|lia].
  (* Hdiv2: n_pre * (n_pre + 1) = 2 * ((n_pre * (n_pre + 1)) ÷ 2) *)
  assert (Hdiv_pos : 0 <= (n_pre * (n_pre + 1)) ÷ 2).
  { apply Z.quot_pos; nia. }
  assert (Hz_eq : 2 * ((n_pre * (n_pre + 1)) ÷ 2) = n_pre * (n_pre + 1)).
  { nia. }
  apply Nat2Z.inj.
  rewrite Nat2Z.inj_mul.
  simpl (Z.of_nat 2).
  rewrite Nat2Z.inj_mul.
  rewrite Nat2Z.inj_add.
  simpl (Z.of_nat 1).
  assert (Z_of_nat_to_nat: forall z, 0 <= z -> Z.of_nat (Z.to_nat z) = z).
  { intros z Hz. apply Z2Nat.inj; [lia|lia|]. rewrite Z2Nat.id. reflexivity. }
  rewrite Z_of_nat_to_nat by exact Hdiv_pos.
  rewrite Z_of_nat_to_nat by lia.
  rewrite Z_of_nat_to_nat by lia.
  nia.
Qed.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  aggressive_pre_process.
  exact (proof_of_sum_to_n_return_wit_1_split_goal_1 n_pre PreH1 PreH2 PreH3).
Qed.