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
From SimpleC.EE.CAV.verify_20260622_22434824577_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p043_pairs_sum_to_zero.
Local Open Scope sac.

Lemma proof_of_p043_pairs_sum_to_zero_safety_wit_4 : p043_pairs_sum_to_zero_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  + dump_pre_spatial.
    assert (i < j_val) by lia.
    match goal with H : pair_sum_int_range _ _ |- _ => apply H end; lia.
  + dump_pre_spatial.
    assert (i < j_val) by lia.
    match goal with H : pair_sum_int_range _ _ |- _ => apply H end; lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold scanned_j. split.
    + match goal with H : scanned_i _ _ _ |- _ => exact H end.
    + intros q Hq_i Hq_n Hq_j. exfalso. lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold scanned_i. intros p q Hpq Hq Hp.
    match goal with H : scanned_j _ _ _ _ |- _ => unfold scanned_j in H; destruct H as [Hsi Hsj] end.
    destruct (Z_lt_le_dec p i) as [Hlt | Hge].
    + apply (Hsi p q Hpq Hq Hlt).
    + assert (p = i) by lia. subst p.
      apply (Hsj q); [exact (proj2 Hpq) | exact Hq | lia].
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold scanned_j. split.
    + match goal with H : scanned_j _ _ _ _ |- _ => unfold scanned_j in H; destruct H as [Hsi _]; exact Hsi end.
    + intros q Hq_i Hq_n Hq_j.
      match goal with H : scanned_j _ _ _ _ |- _ => unfold scanned_j in H; destruct H as [Hsi Hsj] end.
      destruct (Z.eq_dec q j_val) as [Heq | Hneq].
      * subst q. match goal with H : _ <> _ |- _ => exact H end.
      * apply (Hsj q); [exact Hq_i | exact Hq_n | lia].
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_1 : p043_pairs_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_43_spec. split.
      * intros Hex.
        destruct Hex as [i' [j' [Hneq [[Hi'0 Hi'l] [[Hj'0 Hj'l] Hsum]]]]].
        match goal with H : scanned_i _ _ _ |- _ => unfold scanned_i in H; unfold pair_sum_zero in H end.
        destruct (Z_lt_le_dec i' j') as [Hij | Hji].
        -- assert (Hneg : False).
           { apply (H i' j').
             { split; [exact Hi'0 | exact Hij]. }
             { rewrite <- Hlen. exact Hj'l. }
             { lia. }
             { exact Hsum. } }
           exact Hneg.
        -- assert (Hneg : False).
           { apply (H j' i').
             { split; [exact Hj'0 | exact Hji]. }
             { rewrite <- Hlen. exact Hi'l. }
             { lia. }
             { unfold pair_sum_zero. lia. } }
           exact Hneg.
      * intros Hfalse. discriminate.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_2 : p043_pairs_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. discriminate.
    + dump_pre_spatial.
      unfold problem_43_spec. split.
      * intros _. exact I.
      * intros _.
        exists i, j_val. repeat split.
        -- lia.
        -- match goal with H : 0 <= i |- _ => exact H end.
        -- rewrite <- Hlen. match goal with H : i < _ |- _ => exact H end.
        -- lia.
        -- rewrite <- Hlen. match goal with H : j_val < _ |- _ => exact H end.
        -- match goal with H : Znth i input_l 0 + Znth j_val input_l 0 = 0 |- _ => exact H end.
Qed.
