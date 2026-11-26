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
From SimpleC.EE.CAV.verify_20260703_22500725713_p046_fib4 Require Import p046_fib4_goal.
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
  split_pures.
  - dump_pre_spatial.
    subst.
    unfold fib4_step_int_range in H2.
    pose proof (H2 i) as Hstep.
    assert (Hrange_i : 4 <= i <= n_pre) by lia.
    specialize (Hstep Hrange_i).
    destruct Hstep as [_ [_ Hsum]].
    lia.
  - dump_pre_spatial.
    subst.
    unfold fib4_step_int_range in H2.
    pose proof (H2 i) as Hstep.
    assert (Hrange_i : 4 <= i <= n_pre) by lia.
    specialize (Hstep Hrange_i).
    destruct Hstep as [_ [_ Hsum]].
    lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_16 : p046_fib4_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst.
    unfold fib4_step_int_range in H2.
    pose proof (H2 i) as Hstep.
    assert (Hrange_i : 4 <= i <= n_pre) by lia.
    specialize (Hstep Hrange_i).
    destruct Hstep as [_ [Hsum _]].
    lia.
  - dump_pre_spatial.
    subst.
    unfold fib4_step_int_range in H2.
    pose proof (H2 i) as Hstep.
    assert (Hrange_i : 4 <= i <= n_pre) by lia.
    specialize (Hstep Hrange_i).
    destruct Hstep as [_ [Hsum _]].
    lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_17 : p046_fib4_safety_wit_17.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst.
    unfold fib4_step_int_range in H2.
    pose proof (H2 i) as Hstep.
    assert (Hrange_i : 4 <= i <= n_pre) by lia.
    specialize (Hstep Hrange_i).
    destruct Hstep as [Hsum _].
    lia.
  - dump_pre_spatial.
    subst.
    unfold fib4_step_int_range in H2.
    pose proof (H2 i) as Hstep.
    assert (Hrange_i : 4 <= i <= n_pre) by lia.
    specialize (Hstep Hrange_i).
    destruct Hstep as [Hsum _].
    lia.
Qed.

Lemma proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. subst. replace (((i + 1) - 4)) with (i - 3) by lia. reflexivity.
    + dump_pre_spatial. subst. replace (((i + 1) - 3)) with (i - 2) by lia. reflexivity.
    + dump_pre_spatial. subst. replace (((i + 1) - 2)) with (i - 1) by lia. reflexivity.
    + dump_pre_spatial.
      subst.
      assert (Hfib :
        fib4 i =
        fib4 (i - 1) + fib4 (i - 2) + fib4 (i - 3) + fib4 (i - 4)).
      {
        assert (Hplus1 :
          forall m z,
            0 <= z ->
            (Z.to_nat z <= m)%nat ->
            fib4_fuel (S m) z = fib4_fuel m z).
        {
          induction m as [| m IH]; intros z Hz Hle.
          - destruct z as [| p | p].
            + reflexivity.
            + destruct p; simpl in Hle; lia.
            + lia.
          - assert (Hz_case : z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ 4 <= z) by lia.
            destruct Hz_case as [-> | [-> | [-> | [-> | Hz4]]]]; [reflexivity | reflexivity | reflexivity | reflexivity |].
            simpl.
            destruct (Z.eqb_spec z 0); [lia |].
            destruct (Z.eqb_spec z 1); [lia |].
            destruct (Z.eqb_spec z 2); [lia |].
            destruct (Z.eqb_spec z 3); [lia |].
            fold (fib4_fuel (S m) (z - 1)).
            fold (fib4_fuel (S m) (z - 2)).
            fold (fib4_fuel (S m) (z - 3)).
            fold (fib4_fuel (S m) (z - 4)).
            repeat f_equal.
            + apply IH; lia.
            + apply IH; lia.
            + apply IH; lia.
            + apply IH; lia.
        }
        unfold fib4 at 1.
        destruct (Z.to_nat i) as [| n0] eqn:Hi0; [lia|].
        destruct n0 as [| n1]; [lia|].
        destruct n1 as [| n2]; [lia|].
        destruct n2 as [| n3]; [lia|].
        change
          ((if (i =? 0)%Z
            then 0
            else if (i =? 1)%Z
                 then 0
                 else if (i =? 2)%Z
                      then 2
                      else if (i =? 3)%Z
                           then 0
                           else fib4_fuel (S (S (S n3))) (i - 1) +
                                fib4_fuel (S (S (S n3))) (i - 2) +
                                fib4_fuel (S (S (S n3))) (i - 3) +
                                fib4_fuel (S (S (S n3))) (i - 4)) =
           fib4 (i - 1) + fib4 (i - 2) + fib4 (i - 3) + fib4 (i - 4)).
        destruct (Z.eqb_spec i 0); [lia |].
        destruct (Z.eqb_spec i 1); [lia |].
        destruct (Z.eqb_spec i 2); [lia |].
        destruct (Z.eqb_spec i 3); [lia |].
        assert (Hi1 : Z.to_nat (i - 1) = S (S (S n3))).
        {
          rewrite Z2Nat.inj_sub by lia.
          rewrite Hi0.
          simpl.
          reflexivity.
        }
        assert (Hi2 : Z.to_nat (i - 2) = S (S n3)).
        {
          rewrite Z2Nat.inj_sub by lia.
          rewrite Hi0.
          simpl.
          reflexivity.
        }
        assert (Hi3 : Z.to_nat (i - 3) = S n3).
        {
          rewrite Z2Nat.inj_sub by lia.
          rewrite Hi0.
          simpl.
          reflexivity.
        }
        assert (Hi4 : Z.to_nat (i - 4) = n3).
        {
          rewrite Z2Nat.inj_sub by lia.
          rewrite Hi0.
          simpl.
          rewrite Nat.sub_0_r.
          reflexivity.
        }
        replace (fib4_fuel (S (S (S n3))) (i - 1)) with (fib4 (i - 1)).
        2:{
          unfold fib4.
          rewrite Hi1.
          reflexivity.
        }
        replace (fib4_fuel (S (S (S n3))) (i - 2)) with (fib4 (i - 2)).
        2:{
          unfold fib4.
          rewrite Hi2.
          symmetry.
          apply (Hplus1 (S (S n3)) (i - 2)); [lia | rewrite Hi2; lia].
        }
        replace (fib4_fuel (S (S (S n3))) (i - 3)) with (fib4 (i - 3)).
        2:{
          unfold fib4.
          rewrite Hi3.
          symmetry.
          transitivity (fib4_fuel (S (S n3)) (i - 3)).
          - apply (Hplus1 (S (S n3)) (i - 3)); [lia | rewrite Hi3; lia].
          - apply (Hplus1 (S n3) (i - 3)); [lia | rewrite Hi3; lia].
        }
        replace (fib4_fuel (S (S (S n3))) (i - 4)) with (fib4 (i - 4)).
        2:{
          unfold fib4.
          rewrite Hi4.
          symmetry.
          transitivity (fib4_fuel (S (S n3)) (i - 4)).
          - apply (Hplus1 (S (S n3)) (i - 4)); [lia | rewrite Hi4; lia].
          - transitivity (fib4_fuel (S n3) (i - 4)).
            + apply (Hplus1 (S n3) (i - 4)); [lia | rewrite Hi4; lia].
            + apply (Hplus1 n3 (i - 4)); [lia | rewrite Hi4; lia].
        }
        reflexivity.
      }
      replace (((i + 1) - 1)) with i by lia.
      rewrite Hfib.
      lia.
Qed.

Lemma proof_of_p046_fib4_return_wit_1 : p046_fib4_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + subst.
      replace n_pre with (i - 1) by lia.
      reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + subst.
      unfold fib4.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + subst.
      unfold fib4.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + subst.
      unfold fib4.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + lia.
    + subst.
      unfold fib4.
      simpl.
      reflexivity.
Qed.
