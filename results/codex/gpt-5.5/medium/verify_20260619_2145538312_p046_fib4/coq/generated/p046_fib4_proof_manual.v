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
From SimpleC.EE.CAV.verify_20260619_2145538312_p046_fib4 Require Import p046_fib4_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p046_fib4.
Local Open Scope sac.

Lemma proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Proof.
  pre_process.
  assert (Hfuel: forall fuel n,
      0 <= n -> (Z.to_nat n <= fuel)%nat -> fib4_fuel fuel n = fib4 n).
  {
    induction fuel as [fuel IH] using lt_wf_ind; intros n Hn Hle.
    destruct (Z.eq_dec n 0) as [-> | Hn0].
    - unfold fib4. destruct fuel; simpl in *; try lia; reflexivity.
    - destruct (Z.eq_dec n 1) as [-> | Hn1].
      + unfold fib4. destruct fuel; simpl in *; try lia; reflexivity.
      + destruct (Z.eq_dec n 2) as [-> | Hn2].
        * unfold fib4. destruct fuel; simpl in *; try lia; reflexivity.
        * destruct (Z.eq_dec n 3) as [-> | Hn3].
          -- unfold fib4. destruct fuel; simpl in *; try lia; reflexivity.
          -- assert (4 <= n) by lia.
             destruct fuel as [| fuel']; simpl in Hle; try lia.
             simpl.
             repeat (rewrite Z.eqb_neq by lia).
             unfold fib4 at 1.
             replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by
               (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
             simpl.
             repeat (rewrite Z.eqb_neq by lia).
             assert (Hle1: (Z.to_nat (n - 1) <= fuel')%nat) by
               (replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) in Hle by
                  (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia);
                lia).
             assert (Hle2: (Z.to_nat (n - 2) <= fuel')%nat) by
               (assert (Z.to_nat (n - 2) <= Z.to_nat (n - 1))%nat
                  by (apply Z2Nat.inj_le; lia); lia).
             assert (Hle3: (Z.to_nat (n - 3) <= fuel')%nat) by
               (assert (Z.to_nat (n - 3) <= Z.to_nat (n - 1))%nat
                  by (apply Z2Nat.inj_le; lia); lia).
             assert (Hle4: (Z.to_nat (n - 4) <= fuel')%nat) by
               (assert (Z.to_nat (n - 4) <= Z.to_nat (n - 1))%nat
                  by (apply Z2Nat.inj_le; lia); lia).
             rewrite (IH fuel' ltac:(lia) (n - 1)) by lia.
             rewrite (IH fuel' ltac:(lia) (n - 2)) by lia.
             rewrite (IH fuel' ltac:(lia) (n - 3)) by lia.
             rewrite (IH fuel' ltac:(lia) (n - 4)) by lia.
             rewrite (IH (Z.to_nat (n - 1)) ltac:(lia) (n - 1)) by lia.
             rewrite (IH (Z.to_nat (n - 1)) ltac:(lia) (n - 2)) by
               (try lia; apply Z2Nat.inj_le; lia).
             rewrite (IH (Z.to_nat (n - 1)) ltac:(lia) (n - 3)) by
               (try lia; apply Z2Nat.inj_le; lia).
             rewrite (IH (Z.to_nat (n - 1)) ltac:(lia) (n - 4)) by
               (try lia; apply Z2Nat.inj_le; lia).
             reflexivity.
  }
  repeat (apply _derivable1_andp_intros;
    [ solve
        [ entailer!;
          try lia;
          try (replace (i + 1 - 4) with (i - 3) by lia; auto);
          try (replace (i + 1 - 3) with (i - 2) by lia; auto);
          try (replace (i + 1 - 2) with (i - 1) by lia; auto) ]
    | ]).
  apply _derivable1_andp_intros.
  -
    entailer!.
    replace (i + 1 - 1) with i by lia.
    unfold fib4 at 1.
    replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by
      (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
    simpl.
    repeat (rewrite Z.eqb_neq by lia).
    rewrite Hfuel by lia.
    rewrite Hfuel by lia.
    rewrite Hfuel by lia.
    rewrite Hfuel by lia.
    destruct (Z.eqb i 0) eqn:Hi0; [apply Z.eqb_eq in Hi0; lia |].
    destruct (Z.eqb i 1) eqn:Hi1; [apply Z.eqb_eq in Hi1; lia |].
    destruct (Z.eqb i 2) eqn:Hi2; [apply Z.eqb_eq in Hi2; lia |].
    destruct (Z.eqb i 3) eqn:Hi3; [apply Z.eqb_eq in Hi3; lia |].
    lia.
  - apply _derivable1_andp_intros.
    + entailer!.
      intros Hi.
      specialize (H3 (i + 1) ltac:(lia)) as [[Hbc1 Hbc2] [[Hbcd1 Hbcd2] [Hbcde1 Hbcde2]]].
      replace (i + 1 - 4) with (i - 3) in Hbc1, Hbc2 by lia.
      replace (i + 1 - 3) with (i - 2) in Hbcd1, Hbcd2 by lia.
      replace (i + 1 - 2) with (i - 1) in Hbcde1, Hbcde2 by lia.
      replace (i + 1 - 1) with i in Hbcde1, Hbcde2 by lia.
      subst a b c d.
      repeat match goal with
      | |- context [i + 1 - 4] => replace (i + 1 - 4) with (i - 3) by lia
      | |- context [i + 1 - 3] => replace (i + 1 - 3) with (i - 2) by lia
      | |- context [i + 1 - 2] => replace (i + 1 - 2) with (i - 1) by lia
      | H : context [i + 1 - 4] |- _ => replace (i + 1 - 4) with (i - 3) in H by lia
      | H : context [i + 1 - 3] |- _ => replace (i + 1 - 3) with (i - 2) in H by lia
      | H : context [i + 1 - 2] |- _ => replace (i + 1 - 2) with (i - 1) in H by lia
      end.
      assert (Hreci:
        fib4 i = fib4 (i - 1) + fib4 (i - 2) + fib4 (i - 3) + fib4 (i - 4)).
      {
        unfold fib4 at 1.
        replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by
          (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
        simpl.
        repeat (rewrite Z.eqb_neq by lia).
        rewrite Hfuel by lia.
        rewrite Hfuel by lia.
        rewrite Hfuel by lia.
        rewrite Hfuel by lia.
        destruct (Z.eqb i 0) eqn:Hi0; [apply Z.eqb_eq in Hi0; lia |].
        destruct (Z.eqb i 1) eqn:Hi1; [apply Z.eqb_eq in Hi1; lia |].
        destruct (Z.eqb i 2) eqn:Hi2; [apply Z.eqb_eq in Hi2; lia |].
        destruct (Z.eqb i 3) eqn:Hi3; [apply Z.eqb_eq in Hi3; lia |].
        lia.
      }
      rewrite Hreci in Hbcde1, Hbcde2.
      repeat split; lia.
    + apply store_int_undef_store_int.
Qed.

Lemma proof_of_p046_fib4_return_wit_1 : p046_fib4_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_46_spec.
  split; [lia |].
  replace i with (n_pre + 1) in H10 by lia.
  replace (n_pre + 1 - 1) with n_pre in H10 by lia.
  lia.
Qed.

Lemma proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_46_spec, fib4.
  split; [lia |].
  subst n_pre; simpl; reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold problem_46_spec, fib4.
  split; [lia |].
  subst n_pre; simpl; reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold problem_46_spec, fib4.
  split; [lia |].
  subst n_pre; simpl; reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.
Proof.
  pre_process.
  entailer!.
  unfold problem_46_spec, fib4.
  split; [lia |].
  subst n_pre; simpl; reflexivity.
Qed.
