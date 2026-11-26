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
From SimpleC.EE.CAV.verify_20260623_0143498923_p046_fib4 Require Import p046_fib4_goal.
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
  unfold fib4_step_int_range in H3.
  destruct (H3 i (conj H4 H)) as [Hr1 [Hr2 Hr3]].
  split_pures.
  + dump_pre_spatial. rewrite H6, H7, H8, H9. exact (proj2 Hr3).
  + dump_pre_spatial. rewrite H6, H7, H8, H9. exact (proj1 Hr3).
Qed.

Lemma proof_of_p046_fib4_safety_wit_16 : p046_fib4_safety_wit_16.
Proof.
  pre_process.
  unfold fib4_step_int_range in H3.
  destruct (H3 i (conj H4 H)) as [Hr1 [Hr2 Hr3]].
  split_pures.
  + dump_pre_spatial. rewrite H6, H7, H8. exact (proj2 Hr2).
  + dump_pre_spatial. rewrite H6, H7, H8. exact (proj1 Hr2).
Qed.

Lemma proof_of_p046_fib4_safety_wit_17 : p046_fib4_safety_wit_17.
Proof.
  pre_process.
  unfold fib4_step_int_range in H3.
  destruct (H3 i (conj H4 H)) as [Hr1 [Hr2 Hr3]].
  split_pures.
  + dump_pre_spatial. rewrite H6, H7. exact (proj2 Hr1).
  + dump_pre_spatial. rewrite H6, H7. exact (proj1 Hr1).
Qed.

Lemma proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Proof.
  pre_process.
  unfold fib4_step_int_range in H3.
  destruct (H3 i (conj H4 H)) as [Hr1 [Hr2 Hr3]].
  assert (Hfib4_any : forall (fuel1 : nat) (n0 : Z) (fuel2 : nat),
    0 <= n0 -> (Z.to_nat n0 <= fuel1)%nat -> (Z.to_nat n0 <= fuel2)%nat ->
    fib4_fuel fuel1 n0 = fib4_fuel fuel2 n0).
  { induction fuel1 as [| f' IH].
    - intros n0 fuel2 Hn0 Hf1 Hf2.
      assert (Hn0z : n0 = 0).
      { destruct n0; simpl in Hf1; try discriminate; lia. }
      subst n0. simpl. destruct fuel2; simpl; reflexivity.
    - intros n0 fuel2 Hn0 Hf1 Hf2.
      destruct (Z.eq_dec n0 0) as [Hn0z | Hn0z].
      + subst n0. simpl. destruct fuel2; simpl; reflexivity.
      + destruct (Z.eq_dec n0 1) as [Hn0z1 | Hn0z1].
        * subst n0. simpl. destruct fuel2; simpl; reflexivity.
        * destruct (Z.eq_dec n0 2) as [Hn0z2 | Hn0z2].
          -- subst n0. simpl. destruct fuel2; simpl; reflexivity.
          -- destruct (Z.eq_dec n0 3) as [Hn0z3 | Hn0z3].
             ++ subst n0. simpl. destruct fuel2; simpl; reflexivity.
             ++ assert (Hsucc_n0 : Z.to_nat n0 = S (Z.to_nat (n0-1))).
                { rewrite <- (Z2Nat.inj_succ (n0-1)) by lia. f_equal. lia. }
                assert (Hnn0_1 : 0 <= n0-1) by lia.
                assert (Hnn0_2 : 0 <= n0-2) by lia.
                assert (Hnn0_3 : 0 <= n0-3) by lia.
                assert (Hnn0_4 : 0 <= n0-4) by lia.
                assert (Hle21 : (Z.to_nat (n0-2) <= Z.to_nat (n0-1))%nat).
                { destruct (Z2Nat.inj_le (n0-2) (n0-1) Hnn0_2 Hnn0_1) as [Hf _]. apply Hf. lia. }
                assert (Hle31 : (Z.to_nat (n0-3) <= Z.to_nat (n0-1))%nat).
                { destruct (Z2Nat.inj_le (n0-3) (n0-1) Hnn0_3 Hnn0_1) as [Hf _]. apply Hf. lia. }
                assert (Hle41 : (Z.to_nat (n0-4) <= Z.to_nat (n0-1))%nat).
                { destruct (Z2Nat.inj_le (n0-4) (n0-1) Hnn0_4 Hnn0_1) as [Hf _]. apply Hf. lia. }
                assert (Hf1_1 : (Z.to_nat (n0-1) <= f')%nat) by lia.
                assert (Hf1_2 : (Z.to_nat (n0-2) <= f')%nat) by lia.
                assert (Hf1_3 : (Z.to_nat (n0-3) <= f')%nat) by lia.
                assert (Hf1_4 : (Z.to_nat (n0-4) <= f')%nat) by lia.
                destruct fuel2 as [| t'].
                { exfalso. lia. }
                assert (Hf2_1 : (Z.to_nat (n0-1) <= t')%nat) by lia.
                assert (Hf2_2 : (Z.to_nat (n0-2) <= t')%nat) by lia.
                assert (Hf2_3 : (Z.to_nat (n0-3) <= t')%nat) by lia.
                assert (Hf2_4 : (Z.to_nat (n0-4) <= t')%nat) by lia.
                simpl.
                rewrite (IH (n0-1) t' Hnn0_1 Hf1_1 Hf2_1).
                rewrite (IH (n0-2) t' Hnn0_2 Hf1_2 Hf2_2).
                rewrite (IH (n0-3) t' Hnn0_3 Hf1_3 Hf2_3).
                rewrite (IH (n0-4) t' Hnn0_4 Hf1_4 Hf2_4).
                simpl. reflexivity. }
  assert (Hrec : fib4 i = fib4 (i-1) + fib4 (i-2) + fib4 (i-3) + fib4 (i-4)).
  { unfold fib4.
    assert (Hsucc_i : Z.to_nat i = S (Z.to_nat (i-1))).
    { rewrite <- (Z2Nat.inj_succ (i-1)) by lia. f_equal. lia. }
    rewrite Hsucc_i. simpl.
    assert (Hi0 : (i =? 0)%Z = false) by (apply Z.eqb_neq; lia).
    assert (Hi1 : (i =? 1)%Z = false) by (apply Z.eqb_neq; lia).
    assert (Hi2 : (i =? 2)%Z = false) by (apply Z.eqb_neq; lia).
    assert (Hi3 : (i =? 3)%Z = false) by (apply Z.eqb_neq; lia).
    rewrite Hi0, Hi1, Hi2, Hi3. simpl.
    assert (Hnn2 : 0 <= i-2) by lia.
    assert (Hnn3 : 0 <= i-3) by lia.
    assert (Hnn4 : 0 <= i-4) by lia.
    assert (Hnn1 : 0 <= i-1) by lia.
    assert (Hle21 : (Z.to_nat (i-2) <= Z.to_nat (i-1))%nat).
    { destruct (Z2Nat.inj_le (i-2) (i-1) Hnn2 Hnn1) as [Hf _]. apply Hf. lia. }
    assert (Hle31 : (Z.to_nat (i-3) <= Z.to_nat (i-1))%nat).
    { destruct (Z2Nat.inj_le (i-3) (i-1) Hnn3 Hnn1) as [Hf _]. apply Hf. lia. }
    assert (Hle41 : (Z.to_nat (i-4) <= Z.to_nat (i-1))%nat).
    { destruct (Z2Nat.inj_le (i-4) (i-1) Hnn4 Hnn1) as [Hf _]. apply Hf. lia. }
    rewrite (Hfib4_any (Z.to_nat (i-1)) (i-2) (Z.to_nat (i-2)) Hnn2 Hle21 (le_n _)).
    rewrite (Hfib4_any (Z.to_nat (i-1)) (i-3) (Z.to_nat (i-3)) Hnn3 Hle31 (le_n _)).
    rewrite (Hfib4_any (Z.to_nat (i-1)) (i-4) (Z.to_nat (i-4)) Hnn4 Hle41 (le_n _)).
    unfold fib4. reflexivity. }
  entailer!.
  replace (i + 1 - 1) with i by lia.
  rewrite H6, H7, H8, H9.
  rewrite Hrec.
  lia.
Qed.

Lemma proof_of_p046_fib4_return_wit_1 : p046_fib4_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    assert (Hi : i = n_pre + 1) by lia.
    subst i.
    replace ((n_pre + 1) - 1) with n_pre in H9 by lia.
    split.
    + exact H0.
    + exact H9.
Qed.

Lemma proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + exact H4.
    + unfold fib4. simpl. reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + exact H3.
    + unfold fib4. simpl. reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + exact H2.
    + unfold fib4. simpl. reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + exact H0.
    + unfold fib4. simpl. reflexivity.
Qed.
