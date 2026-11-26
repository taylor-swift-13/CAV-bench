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
From SimpleC.EE.CAV.verify_20260704_13343528290_p063_fibfib Require Import p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p063_fibfib.
Local Open Scope sac.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  lazymatch goal with
  | Hrange_fun : fibfib_step_int_range n_pre |- _ =>
      pose proof (Hrange_fun i) as Hrange
  end.
  assert (Hi_range : 3 <= i <= n_pre) by lia.
  specialize (Hrange Hi_range).
  destruct Hrange as [Hab Hsum].
  destruct Hab as [Hab_lo Hab_hi].
  destruct Hsum as [Hsum_lo Hsum_hi].
  subst a b c.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_3 : p063_fibfib_entail_wit_3.
Proof.
  pre_process.
  assert (Hfibfib_rec :
    forall k,
      3 <= k ->
      fibfib k = fibfib (k - 1) + fibfib (k - 2) + fibfib (k - 3)).
  {
    intros k Hk.
    assert (Hk_nat : (3 <= Z.to_nat k)%nat).
    {
      replace 3%nat with (Z.to_nat 3) by reflexivity.
      apply Z2Nat.inj_le; lia.
    }
    destruct (Z.to_nat k) as [| [| [| m]]] eqn:Hk_eq; try lia.
    assert (Hk1 : Z.to_nat (k - 1) = S (S m)).
    {
      rewrite Z2Nat.inj_sub by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      rewrite Hk_eq.
      simpl.
      lia.
    }
    assert (Hk2 : Z.to_nat (k - 2) = S m).
    {
      rewrite Z2Nat.inj_sub by lia.
      replace (Z.to_nat 2) with 2%nat by reflexivity.
      rewrite Hk_eq.
      simpl.
      lia.
    }
    assert (Hk3 : Z.to_nat (k - 3) = m).
    {
      rewrite Z2Nat.inj_sub by lia.
      replace (Z.to_nat 3) with 3%nat by reflexivity.
      rewrite Hk_eq.
      simpl.
      lia.
    }
    unfold fibfib.
    rewrite Hk_eq, Hk1, Hk2, Hk3.
    simpl.
    repeat rewrite Nat2Z.inj_add.
    reflexivity.
  }
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&("next")) (a + b + c)).
    cancel ((&( "next")) # Int |->_).
  - subst a b c.
    split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. replace (i + 1 - 3) with (i - 2) by lia. reflexivity.
    + dump_pre_spatial. replace (i + 1 - 2) with (i - 1) by lia. reflexivity.
    + dump_pre_spatial.
      replace (i + 1 - 1) with i by lia.
      pose proof (Hfibfib_rec i) as Hrec.
      specialize (Hrec ltac:(lia)).
      lia.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + assert (Hi : i = n_pre + 1) by lia.
      lazymatch goal with
      | Hc : c = fibfib (i - 1) |- _ =>
          rewrite Hi in Hc;
          replace (n_pre + 1 - 1) with n_pre in Hc by lia;
          exact Hc
      end.
Qed.

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + rewrite H.
      vm_compute.
      reflexivity.
Qed.
