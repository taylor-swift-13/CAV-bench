Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_21584227758_p046_fib4 Require Import p046_fib4_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p046_fib4.
Local Open Scope sac.

Lemma proof_of_p046_fib4_safety_wit_14 : p046_fib4_safety_wit_14.
Proof.
  pre_process.
  assert (Hrange := H3 i).
  assert (Hiv : 4 <= i <= n_pre) by lia.
  specialize (Hrange Hiv).
  destruct Hrange as [_ [_ Hsum]].
  split_pures.
  - dump_pre_spatial. rewrite H6, H7, H8, H9. lia.
  - dump_pre_spatial. rewrite H6, H7, H8, H9. lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_15 : p046_fib4_safety_wit_15.
Proof.
  pre_process.
  assert (Hrange := H3 i).
  assert (Hiv : 4 <= i <= n_pre) by lia.
  specialize (Hrange Hiv).
  destruct Hrange as [_ [Hsum _]].
  split_pures.
  - dump_pre_spatial. rewrite H6, H7, H8. lia.
  - dump_pre_spatial. rewrite H6, H7, H8. lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_16 : p046_fib4_safety_wit_16.
Proof.
  pre_process.
  assert (Hrange := H3 i).
  assert (Hiv : 4 <= i <= n_pre) by lia.
  specialize (Hrange Hiv).
  destruct Hrange as [Hsum _].
  split_pures.
  - dump_pre_spatial. rewrite H6, H7. lia.
  - dump_pre_spatial. rewrite H6, H7. lia.
Qed.

Lemma proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply store_int_undef_store_int.
    cancel ((( &( "next" ) )) # Int |->_).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. replace (((i + 1) - 4)) with (i - 3) by lia. exact H7.
    + dump_pre_spatial. replace (((i + 1) - 3)) with (i - 2) by lia. exact H8.
    + dump_pre_spatial. replace (((i + 1) - 2)) with (i - 1) by lia. exact H9.
    + dump_pre_spatial.
      replace (((i + 1) - 1)) with i by lia.
      assert (Hfib_nat_fuel : forall (n fuel : nat),
                (n <= fuel)%nat ->
                fib4_fuel fuel (Z.of_nat n) = Z.of_nat (fib4_nat n)).
      {
        apply (well_founded_induction
                 lt_wf
                 (fun m => forall fuel : nat,
                    (m <= fuel)%nat ->
                    fib4_fuel fuel (Z.of_nat m) = Z.of_nat (fib4_nat m))).
        intros m IH fuel Hle.
        destruct fuel as [| fuel]; [destruct m; [reflexivity | lia] |].
        destruct m as [| [| [| [| n]]]]; cbn [fib4_fuel fib4_nat]; try reflexivity.
        remember (Z.of_nat (S (S (S (S n))))) as z eqn:Hz.
        change
          (fib4_fuel (S fuel) z =
           Z.of_nat (fib4_nat (S (S (S n))) + fib4_nat (S (S n)) + fib4_nat (S n) + fib4_nat n)).
        cbn [fib4_fuel fib4_nat].
        assert (Hz0 : (z =? 0)%Z = false) by (apply Z.eqb_neq; subst z; lia).
        assert (Hz1 : (z =? 1)%Z = false) by (apply Z.eqb_neq; subst z; lia).
        assert (Hz2 : (z =? 2)%Z = false) by (apply Z.eqb_neq; subst z; lia).
        assert (Hz3 : (z =? 3)%Z = false) by (apply Z.eqb_neq; subst z; lia).
        rewrite Hz0, Hz1, Hz2, Hz3.
        replace (z - 1) with (Z.of_nat (S (S (S n)))) by (subst z; lia).
        replace (z - 2) with (Z.of_nat (S (S n))) by (subst z; lia).
        replace (z - 3) with (Z.of_nat (S n)) by (subst z; lia).
        replace (z - 4) with (Z.of_nat n) by (subst z; lia).
        rewrite (IH (S (S (S n))) ltac:(lia) fuel ltac:(lia)).
        rewrite (IH (S (S n)) ltac:(lia) fuel ltac:(lia)).
        rewrite (IH (S n) ltac:(lia) fuel ltac:(lia)).
        rewrite (IH n ltac:(lia) fuel ltac:(lia)).
        simpl fib4_nat.
        repeat rewrite Nat2Z.inj_add.
        reflexivity.
      }
      assert (Hi_nat : i = Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      rewrite Hi_nat.
      destruct (Z.to_nat i) as [| [| [| [| k]]]]; try lia.
      rewrite Hi_nat in H6, H7, H8, H9.
      replace (Z.of_nat (S (S (S (S k)))) - 4) with (Z.of_nat k) in H6 by lia.
      replace (Z.of_nat (S (S (S (S k)))) - 3) with (Z.of_nat (S k)) in H7 by lia.
      replace (Z.of_nat (S (S (S (S k)))) - 2) with (Z.of_nat (S (S k))) in H8 by lia.
      replace (Z.of_nat (S (S (S (S k)))) - 1) with (Z.of_nat (S (S (S k)))) in H9 by lia.
      assert (Ha : a = Z.of_nat (fib4_nat k)).
      {
        rewrite H6.
        unfold fib4.
        eapply Hfib_nat_fuel.
        rewrite Nat2Z.id.
        lia.
      }
      assert (Hb : b = Z.of_nat (fib4_nat (S k))).
      {
        rewrite H7.
        unfold fib4.
        eapply Hfib_nat_fuel.
        rewrite Nat2Z.id.
        lia.
      }
      assert (Hc : c = Z.of_nat (fib4_nat (S (S k)))).
      {
        rewrite H8.
        unfold fib4.
        eapply Hfib_nat_fuel.
        rewrite Nat2Z.id.
        lia.
      }
      assert (Hd : d = Z.of_nat (fib4_nat (S (S (S k))))).
      {
        rewrite H9.
        unfold fib4.
        eapply Hfib_nat_fuel.
        rewrite Nat2Z.id.
        lia.
      }
      rewrite Ha, Hb, Hc, Hd.
      symmetry.
      unfold fib4.
      replace (Z.to_nat (Z.of_nat (S (S (S (S k)))))) with (S (S (S (S k)))) by (symmetry; apply Nat2Z.id).
      rewrite (Hfib_nat_fuel (S (S (S (S k)))) (S (S (S (S k))))) by lia.
      simpl fib4_nat.
      repeat rewrite Nat2Z.inj_add.
      lia.
Qed.

Lemma proof_of_p046_fib4_return_wit_1 : p046_fib4_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + assert (Hi : i = n_pre + 1) by lia.
      rewrite Hi in H9.
      replace (n_pre + 1 - 1) with n_pre in H9 by lia.
      exact H9.
Qed.

Lemma proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + rewrite H.
      vm_compute.
      reflexivity.
Qed.
