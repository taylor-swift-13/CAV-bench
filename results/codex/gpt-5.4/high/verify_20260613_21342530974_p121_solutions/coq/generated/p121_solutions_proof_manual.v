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
From SimpleC.EE.CAV.verify_20260613_21342530974_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p121_solutions.
Local Open Scope sac.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  assert (Hidx : 2 * i < Zlength lv) by lia.
  pose proof (H5 i H6 Hidx) as [_ Hbound].
  replace (Znth (2 * i) lv 0) with (Znth (i * 2) lv 0) in Hbound by (f_equal; lia).
  match goal with
  | Hs : s = sum_odd_at_even_upto i lv |- _ => rewrite <- Hs in Hbound
  end.
  entailer!.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  match goal with
  | Hs : s = sum_odd_at_even_upto i lv |- _ => rewrite Hs
  end.
  unfold sum_odd_at_even_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  replace
    (match i with
     | 0 => 0
     | Z.pos y' => Z.pos y'~0
     | Z.neg y' => Z.neg y'~0
     end)
    with (i * 2) by (destruct i; simpl; lia).
  rewrite H.
  reflexivity.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  match goal with
  | Hs : s = sum_odd_at_even_upto i lv |- _ => rewrite Hs
  end.
  unfold sum_odd_at_even_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  replace
    (match i with
     | 0 => 0
     | Z.pos y' => Z.pos y'~0
     | Z.neg y' => Z.neg y'~0
     end)
    with (i * 2) by (destruct i; simpl; lia).
  destruct (Z.eqb (Znth (i * 2) lv 0 % 2) 1) eqn:Heqb.
  - apply Z.eqb_eq in Heqb.
    exfalso; apply H; exact Heqb.
  - reflexivity.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_121_spec.
  match goal with
  | Hs : s = sum_odd_at_even_upto i lv |- _ => rewrite Hs
  end.
  unfold sum_odd_at_even_upto.
  assert (Hfreeze : forall n,
    sum_odd_at_even_upto_nat (Z.to_nat i + n) lv =
    sum_odd_at_even_upto_nat (Z.to_nat i) lv).
  { intro n.
    induction n as [|n IH].
    - rewrite Nat.add_0_r.
      reflexivity.
    - replace (Z.to_nat i + S n)%nat with (S (Z.to_nat i + n)) by lia.
      simpl.
      rewrite IH.
      replace (Z.of_nat (Z.to_nat i + n)) with (i + Z.of_nat n) by lia.
      replace
        (match i + Z.of_nat n with
         | 0 => 0
         | Z.pos y' => Z.pos y'~0
         | Z.neg y' => Z.neg y'~0
         end)
        with (2 * (i + Z.of_nat n)) by (destruct (i + Z.of_nat n); simpl; lia).
      assert (Hz : Znth (2 * (i + Z.of_nat n)) lv 0 = 0).
      { rewrite <- app_nil_r with (l := lv).
        rewrite app_Znth2 by lia.
        unfold Znth.
        simpl.
        destruct (Z.to_nat
          (match i + Z.of_nat n with
           | 0 => 0
           | Z.pos y' => Z.pos y'~0
           | Z.neg y' => Z.neg y'~0
           end - Zlength lv)); reflexivity.
      }
      rewrite Hz.
      simpl.
      reflexivity.
  }
  assert (Hsplit : Z.to_nat (Zlength lv) = (Z.to_nat i + Z.to_nat (Zlength lv - i))%nat) by lia.
  rewrite Hsplit.
  rewrite (Hfreeze (Z.to_nat (Zlength lv - i))).
  reflexivity.
Qed.
