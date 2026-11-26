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
From SimpleC.EE.CAV.verify_20260625_21545028669_p046_fib4 Require Import p046_fib4_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p046_fib4.
Local Open Scope sac.

Lemma proof_of_p046_fib4_safety_wit_15 : p046_fib4_safety_wit_15.
Proof.
  pre_process.
  match goal with
  | H : fib4_step_int_range n_pre |- _ =>
      destruct (H i) as [_ [_ Hsum]]; [lia |]
  end.
  subst.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_16 : p046_fib4_safety_wit_16.
Proof.
  pre_process.
  match goal with
  | H : fib4_step_int_range n_pre |- _ =>
      destruct (H i) as [_ [Hsum _]]; [lia |]
  end.
  subst.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_17 : p046_fib4_safety_wit_17.
Proof.
  pre_process.
  match goal with
  | H : fib4_step_int_range n_pre |- _ =>
      destruct (H i) as [Hsum [_ _]]; [lia |]
  end.
  subst.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Proof.
  pre_process.
  replace ((i + 1) - 4) with (i - 3) by lia.
  replace ((i + 1) - 3) with (i - 2) by lia.
  replace ((i + 1) - 2) with (i - 1) by lia.
  replace ((i + 1) - 1) with i by lia.
  assert (Hstable : forall m, 0 <= m ->
    forall extra, fib4_fuel (Z.to_nat m + extra)%nat m = fib4 m).
  {
    intros m Hm extra.
    revert extra.
    refine (Z_lt_induction
      (fun x : Z => (0 <= x)%Z -> forall extra : nat,
        fib4_fuel (Z.to_nat x + extra)%nat x = fib4 x) _ m Hm Hm).
    intros x IH Hx extra.
    destruct (Z_lt_ge_dec x 4) as [Hlt | Hge].
    - assert (x = 0 \/ x = 1 \/ x = 2 \/ x = 3) as Hcases by lia.
      repeat match goal with
      | H : _ \/ _ |- _ => destruct H as [-> | H]
      end; subst; destruct extra; reflexivity.
    - unfold fib4.
      replace (Z.to_nat x + extra)%nat with (S (Z.to_nat (x - 1) + extra))%nat.
      2:{ replace (Z.to_nat x) with (S (Z.to_nat (x - 1))). lia.
          rewrite <- Z2Nat.inj_succ by lia.
          replace (Z.succ (x - 1)) with x by lia.
          reflexivity. }
      replace (Z.to_nat x) with (S (Z.to_nat (x - 1))).
      2:{ rewrite <- Z2Nat.inj_succ by lia.
          replace (Z.succ (x - 1)) with x by lia.
          reflexivity. }
      simpl.
      destruct (Z.eqb_spec x 0) as [-> | ?]; [lia |].
      destruct (Z.eqb_spec x 1) as [-> | ?]; [lia |].
      destruct (Z.eqb_spec x 2) as [-> | ?]; [lia |].
      destruct (Z.eqb_spec x 3) as [-> | ?]; [lia |].
      replace (fib4_fuel (Z.to_nat (x - 1) + extra) (x - 1)) with (fib4 (x - 1)).
      2:{ symmetry; apply IH; lia. }
      replace (fib4_fuel (Z.to_nat (x - 1) + extra) (x - 2)) with (fib4 (x - 2)).
      2:{ replace (Z.to_nat (x - 1) + extra)%nat with (Z.to_nat (x - 2) + S extra)%nat.
          - symmetry; apply IH; lia.
          - replace (Z.to_nat (x - 1)) with (S (Z.to_nat (x - 2))) by
              (rewrite <- Z2Nat.inj_succ by lia;
               replace (Z.succ (x - 2)) with (x - 1) by lia;
               reflexivity); lia. }
      replace (fib4_fuel (Z.to_nat (x - 1) + extra) (x - 3)) with (fib4 (x - 3)).
      2:{ replace (Z.to_nat (x - 1) + extra)%nat with (Z.to_nat (x - 3) + S (S extra))%nat.
          - symmetry; apply IH; lia.
          - replace (Z.to_nat (x - 1)) with (S (S (Z.to_nat (x - 3)))) by
              (do 2 (rewrite <- Z2Nat.inj_succ by lia);
               replace (Z.succ (Z.succ (x - 3))) with (x - 1) by lia;
               reflexivity); lia. }
      replace (fib4_fuel (Z.to_nat (x - 1) + extra) (x - 4)) with (fib4 (x - 4)).
      2:{ replace (Z.to_nat (x - 1) + extra)%nat with (Z.to_nat (x - 4) + S (S (S extra)))%nat.
          - symmetry; apply IH; lia.
          - replace (Z.to_nat (x - 1)) with (S (S (S (Z.to_nat (x - 4))))) by
              (do 3 (rewrite <- Z2Nat.inj_succ by lia);
               replace (Z.succ (Z.succ (Z.succ (x - 4)))) with (x - 1) by lia;
               reflexivity); lia. }
      replace (fib4_fuel (Z.to_nat (x - 1)) (x - 1)) with (fib4 (x - 1)).
      2:{ rewrite <- (Nat.add_0_r (Z.to_nat (x - 1))); symmetry; apply IH; lia. }
      replace (fib4_fuel (Z.to_nat (x - 1)) (x - 2)) with (fib4 (x - 2)).
      2:{ replace (Z.to_nat (x - 1)) with (Z.to_nat (x - 2) + 1)%nat.
          - symmetry; apply IH; lia.
          - replace (Z.to_nat (x - 1)) with (S (Z.to_nat (x - 2))) by
              (rewrite <- Z2Nat.inj_succ by lia;
               replace (Z.succ (x - 2)) with (x - 1) by lia;
               reflexivity); lia. }
      replace (fib4_fuel (Z.to_nat (x - 1)) (x - 3)) with (fib4 (x - 3)).
      2:{ replace (Z.to_nat (x - 1)) with (Z.to_nat (x - 3) + 2)%nat.
          - symmetry; apply IH; lia.
          - replace (Z.to_nat (x - 1)) with (S (S (Z.to_nat (x - 3)))) by
              (do 2 (rewrite <- Z2Nat.inj_succ by lia);
               replace (Z.succ (Z.succ (x - 3))) with (x - 1) by lia;
               reflexivity); lia. }
      replace (fib4_fuel (Z.to_nat (x - 1)) (x - 4)) with (fib4 (x - 4)).
      2:{ replace (Z.to_nat (x - 1)) with (Z.to_nat (x - 4) + 3)%nat.
          - symmetry; apply IH; lia.
          - replace (Z.to_nat (x - 1)) with (S (S (S (Z.to_nat (x - 4))))) by
              (do 3 (rewrite <- Z2Nat.inj_succ by lia);
               replace (Z.succ (Z.succ (Z.succ (x - 4)))) with (x - 1) by lia;
               reflexivity); lia. }
      reflexivity.
  }
  assert (Hstep :
    fib4 i = fib4 (i - 1) + fib4 (i - 2) + fib4 (i - 3) + fib4 (i - 4)).
  {
    unfold fib4 at 1.
    replace (Z.to_nat i) with (S (Z.to_nat (i - 1))).
    2:{ rewrite <- Z2Nat.inj_succ by lia.
        replace (Z.succ (i - 1)) with i by lia.
        reflexivity. }
    simpl.
    destruct (Z.eqb_spec i 0) as [-> | ?]; [lia |].
    destruct (Z.eqb_spec i 1) as [-> | ?]; [lia |].
    destruct (Z.eqb_spec i 2) as [-> | ?]; [lia |].
    destruct (Z.eqb_spec i 3) as [-> | ?]; [lia |].
    replace (fib4_fuel (Z.to_nat (i - 1)) (i - 1)) with (fib4 (i - 1)).
    2:{ rewrite <- (Nat.add_0_r (Z.to_nat (i - 1))); symmetry; apply Hstable; lia. }
    replace (fib4_fuel (Z.to_nat (i - 1)) (i - 2)) with (fib4 (i - 2)).
    2:{ replace (Z.to_nat (i - 1)) with (Z.to_nat (i - 2) + 1)%nat.
        - symmetry; apply Hstable; lia.
        - replace (Z.to_nat (i - 1)) with (S (Z.to_nat (i - 2))) by
            (rewrite <- Z2Nat.inj_succ by lia;
             replace (Z.succ (i - 2)) with (i - 1) by lia;
             reflexivity); lia. }
    replace (fib4_fuel (Z.to_nat (i - 1)) (i - 3)) with (fib4 (i - 3)).
    2:{ replace (Z.to_nat (i - 1)) with (Z.to_nat (i - 3) + 2)%nat.
        - symmetry; apply Hstable; lia.
        - replace (Z.to_nat (i - 1)) with (S (S (Z.to_nat (i - 3)))) by
            (do 2 (rewrite <- Z2Nat.inj_succ by lia);
             replace (Z.succ (Z.succ (i - 3))) with (i - 1) by lia;
             reflexivity); lia. }
    replace (fib4_fuel (Z.to_nat (i - 1)) (i - 4)) with (fib4 (i - 4)).
    2:{ replace (Z.to_nat (i - 1)) with (Z.to_nat (i - 4) + 3)%nat.
        - symmetry; apply Hstable; lia.
        - replace (Z.to_nat (i - 1)) with (S (S (S (Z.to_nat (i - 4))))) by
            (do 3 (rewrite <- Z2Nat.inj_succ by lia);
             replace (Z.succ (Z.succ (Z.succ (i - 4)))) with (i - 1) by lia;
             reflexivity); lia. }
    reflexivity.
  }
  assert (Hrec :
    (((fib4 (i - 4) + fib4 (i - 3)) + fib4 (i - 2)) + fib4 (i - 1)) =
    fib4 i) by lia.
  subst.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity;
      exact Hrec.
Qed.

Lemma proof_of_p046_fib4_entail_wit_3 : p046_fib4_entail_wit_3.
Proof.
  pre_process.
  assert (i = n_pre + 1) by lia.
  subst i.
  replace (n_pre + 1 - 4) with (n_pre - 3) in * by lia.
  replace (n_pre + 1 - 3) with (n_pre - 2) in * by lia.
  replace (n_pre + 1 - 2) with (n_pre - 1) in * by lia.
  replace (n_pre + 1 - 1) with n_pre in * by lia.
  subst.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try solve
      [ lia
      | reflexivity
      | unfold problem_46_spec; split; [lia | reflexivity] ].
Qed.

Lemma proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial;
      vm_compute; split; [congruence | reflexivity].
Qed.

Lemma proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial;
      vm_compute; split; [congruence | reflexivity].
Qed.

Lemma proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial;
      vm_compute; split; [congruence | reflexivity].
Qed.

Lemma proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial;
      vm_compute; split; [congruence | reflexivity].
Qed.
