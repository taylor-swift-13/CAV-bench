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
From SimpleC.EE.CAV.verify_20260615_16381421510_p055_fib Require Import p055_fib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p055_fib.
Local Open Scope sac.

Lemma proof_of_p055_fib_safety_wit_4 : p055_fib_safety_wit_4.
Proof.
  pre_process.
  assert (Hrange : INT_MIN <= fib_seq (i - 2) + fib_seq (i - 1) <= INT_MAX).
  { apply H3. lia. }
  split_pures.
  - lia.
  - lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  - lia.
  - lia.
  - exact H.
  - exact H0.
  - lia.
  - lia.
  - unfold fib_seq, fib_seq_fuel. simpl. reflexivity.
  - unfold fib_seq, fib_seq_fuel. simpl. reflexivity.
Qed.

Lemma proof_of_p055_fib_entail_wit_2 : p055_fib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply store_int_undef_store_int.
    cancel ((( &( "c" ) )) # Int |->_).
  - split_pures.
    + exact H0.
    + exact H1.
    + exact H2.
    + exact H3.
    + lia.
    + lia.
    + replace ((i + 1) - 2) with (i - 1) by lia.
      exact H7.
    + assert (Hi : 2 <= i) by lia.
      unfold fib_seq at 2.
      unfold fib_seq_fuel.
      rewrite Z.eqb_neq by lia.
      rewrite Z.eqb_neq by lia.
      replace (Z.to_nat i) with (S (Z.to_nat i - 1)%nat).
      2: {
        rewrite Z2Nat.inj_sub by lia.
        destruct (Z.to_nat i); simpl; lia.
      }
      simpl.
      rewrite Z.eqb_neq by lia.
      replace (i - 1 - 1) with (i - 2) by lia.
      replace (i - 1) with ((i + 1) - 2) by lia.
      replace (i - 2) with ((i + 1) - 3) by lia.
      rewrite <- H7.
      rewrite <- H6.
      reflexivity.
Qed.

Lemma proof_of_p055_fib_return_wit_1 : p055_fib_return_wit_1.
Proof.
  pre_process.
  unfold problem_55_spec.
  split_pures.
  - lia.
  - assert (Hi : i = n_pre + 1) by lia.
    rewrite Hi in H7.
    replace (n_pre + 1 - 1) with n_pre in H7 by lia.
    exact H7.
Qed.
