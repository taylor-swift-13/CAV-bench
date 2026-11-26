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
From SimpleC.EE.CAV.verify_20260615_23301710997_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p155_even_odd_count.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process.
  unfold digit_count_state, count_result_c, c_digits, Zabs.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat split; try lia.
      exists (Z.to_nat retval + 1)%nat.
      split.
      * right.
        rewrite Nat2Z.inj_add.
        rewrite Z2Nat.id by lia.
        lia.
      * split.
        -- rewrite <- H0.
           apply Z.eqb_neq in H.
           rewrite H.
           reflexivity.
        -- assert (Hlenfuel: forall fuel n, Zlength (c_digits_fuel fuel n) <= Z.of_nat fuel).
           {
             intros fuel0.
             induction fuel0 as [| fuel0 IH]; intros n.
             - rewrite Zlength_nil. lia.
             - simpl.
               destruct (Z.abs n =? 0)%Z eqn:Hz.
               + rewrite Zlength_nil. lia.
               + rewrite Zlength_cons.
                 specialize (IH (Z.abs n ÷ 10)).
                 lia.
           }
           pose proof (Hlenfuel (Z.to_nat retval + 1)%nat retval) as Hlen.
           rewrite Nat2Z.inj_add in Hlen.
           rewrite Z2Nat.id in Hlen by lia.
           lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  pre_process.
  unfold digit_count_state, count_result_c, c_digits, Zabs.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat split; try lia.
      exists O.
      split.
      * left; lia.
      * split.
        -- rewrite <- H0.
           rewrite H.
           simpl.
           reflexivity.
        -- rewrite <- H0.
           rewrite H.
           simpl.
           lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2_1 : p155_even_odd_count_entail_wit_2_1.
Proof.
  pre_process.
Abort.

Lemma proof_of_p155_even_odd_count_entail_wit_2_2 : p155_even_odd_count_entail_wit_2_2.
Proof.
  pre_process.
Abort.

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  pre_process.
Abort.

Lemma proof_of_p155_even_odd_count_partial_solve_wit_1_pure : p155_even_odd_count_partial_solve_wit_1_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_partial_solve_wit_1 : p155_even_odd_count_partial_solve_wit_1.
Proof.
  intro.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_partial_solve_wit_2 : p155_even_odd_count_partial_solve_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_partial_solve_wit_3_pure : p155_even_odd_count_partial_solve_wit_3_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_partial_solve_wit_3 : p155_even_odd_count_partial_solve_wit_3.
Proof.
  intro.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_partial_solve_wit_4 : p155_even_odd_count_partial_solve_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p155_even_odd_count_partial_solve_wit_5 : p155_even_odd_count_partial_solve_wit_5.
Proof.
  pre_process.
Qed.
