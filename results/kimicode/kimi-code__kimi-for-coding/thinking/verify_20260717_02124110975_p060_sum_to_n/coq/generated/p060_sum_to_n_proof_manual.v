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
From SimpleC.EE.CAV.verify_20260717_02124110975_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.verify_20260717_02124110975_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p060_sum_to_n.
Local Open Scope sac.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_60_spec_z, problem_60_spec, problem_60_pre_z in *.
    assert (Heven : Z.even (n_pre * (n_pre + 1)) = true).
    { rewrite Z.even_mul.
      replace (Z.even (n_pre + 1)) with (Z.odd n_pre).
      - rewrite <- (Z.orb_even_odd n_pre). reflexivity.
      - symmetry. apply Z.even_succ. }
    pose proof (Z.even_spec (n_pre * (n_pre + 1))) as Heven_spec.
    apply Heven_spec in Heven. clear Heven_spec.
    destruct Heven as [k Hk].
    assert (Hdiv : (2 | n_pre * (n_pre + 1))%Z) by (exists k; replace (k * 2) with (2 * k); [exact Hk | apply Z.mul_comm]).
    assert (Heq : (n_pre * (n_pre + 1)) ÷ 2 = k).
    { rewrite Z.quot_div_exact by (auto with zarith; exact Hdiv).
      rewrite Hk. replace (2 * k) with (k * 2); [apply Z.div_mul; auto with zarith | apply Z.mul_comm]. }
    assert (Hnat : Z.to_nat (n_pre * (n_pre + 1)) = (2 * Z.to_nat k)%nat).
    { rewrite Hk. rewrite Z2Nat.inj_mul by auto with zarith. simpl. reflexivity. }
    assert (Hadd : (Z.to_nat n_pre + 1)%nat = Z.to_nat (n_pre + 1)).
    { change 1%nat with (Z.to_nat 1%Z).
      rewrite <- Z2Nat.inj_add by auto with zarith. reflexivity. }
    rewrite Heq.
    rewrite Hadd.
    rewrite <- Z2Nat.inj_mul by auto with zarith.
    rewrite <- Hnat.
    reflexivity.
Qed.
