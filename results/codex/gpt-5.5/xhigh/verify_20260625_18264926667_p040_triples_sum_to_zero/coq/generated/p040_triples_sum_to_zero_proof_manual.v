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
From SimpleC.EE.CAV.verify_20260625_18264926667_p040_triples_sum_to_zero Require Import p040_triples_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p040_triples_sum_to_zero.
Local Open Scope sac.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_6 : p040_triples_sum_to_zero_safety_wit_6.
Proof.
  pre_process.
  pose proof (H9 i j k ltac:(lia) ltac:(lia) ltac:(lia)) as [_ Hsum].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_7 : p040_triples_sum_to_zero_safety_wit_7.
Proof.
  pre_process.
  pose proof (H9 i j k ltac:(lia) ltac:(lia) ltac:(lia)) as [Hsum _].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_1 : p040_triples_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; exact H2.
  - dump_pre_spatial.
    unfold scanned_i.
    intros p q r Hp _ _ Hp0.
    lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_2 : p040_triples_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; exact H6.
  - dump_pre_spatial.
    unfold scanned_j.
    split.
    + exact H7.
    + intros q r Hiq _ _ Hq.
      lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_3 : p040_triples_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; exact H8.
  - dump_pre_spatial.
    unfold scanned_k.
    split.
    + exact H9.
    + intros r Hjr Hr.
      lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_4 : p040_triples_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l_pre l_size_pre input_l).
    sep_apply_l_atomic (store_int_undef_store_int (&( "k")) k).
    cancel (&( "k") # Int |->_).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; exact H9.
  - dump_pre_spatial.
    unfold scanned_k in H10.
    destruct H10 as [Hsj Hk].
    unfold scanned_j in *.
    destruct Hsj as [Hsi Hj].
    split.
    + exact Hsi.
    + intros q r Hiq Hqr Hrn Hq.
      assert (Hkn : k = l_size_pre) by lia.
      destruct (Z_lt_ge_dec q j) as [Hqj | Hjq].
      * apply (Hj q r); lia.
      * assert (q = j) by lia.
        subst q.
        apply (Hk r); lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_5 : p040_triples_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; exact H10.
  - dump_pre_spatial.
    unfold scanned_k in *.
    destruct H11 as [Hsj Hk].
    split.
    + exact Hsj.
    + intros r Hjr Hr.
      destruct (Z_lt_ge_dec r k) as [Hrk | Hkr].
      * apply (Hk r); lia.
      * assert (r = k) by lia.
        subst r.
        unfold triple_sum_zero.
        lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_6 : p040_triples_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l_pre l_size_pre input_l).
    sep_apply_l_atomic (store_int_undef_store_int (&( "j")) j).
    cancel (&( "j") # Int |->_).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; exact H8.
  - dump_pre_spatial.
    unfold scanned_j in H9.
    destruct H9 as [Hsi Hj].
    unfold scanned_i in *.
    intros p q r Hpq Hqr Hrn Hp.
    assert (Hjn : j = l_size_pre) by lia.
    destruct (Z_lt_ge_dec p i) as [Hpi | Hip].
    + apply (Hsi p q r); lia.
    + assert (p = i) by lia.
      subst p.
      apply (Hj q r); lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_1 : p040_triples_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  Left.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - dump_pre_spatial; lia.
  - dump_pre_spatial.
    unfold problem_40_spec.
    split.
    + intros [a [b [c [Hab [Hac [Hbc [Ha [Hb [Hc Hsum]]]]]]]]].
      unfold scanned_i in H7.
      assert (Hin : i = l_size_pre) by lia.
      subst i.
      destruct (Z_lt_ge_dec a b) as [Hablt | Habge];
      destruct (Z_lt_ge_dec a c) as [Haclt | Hacge];
      destruct (Z_lt_ge_dec b c) as [Hbclt | Hbcge];
      first
        [ specialize (H7 a b c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
          unfold triple_sum_zero in H7; lia
        | specialize (H7 a c b ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
          unfold triple_sum_zero in H7; lia
        | specialize (H7 b a c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
          unfold triple_sum_zero in H7; lia
        | specialize (H7 b c a ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
          unfold triple_sum_zero in H7; lia
        | specialize (H7 c a b ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
          unfold triple_sum_zero in H7; lia
        | specialize (H7 c b a ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
          unfold triple_sum_zero in H7; lia ].
    + intros Hfalse.
      discriminate Hfalse.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_2 : p040_triples_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  Right.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - dump_pre_spatial; lia.
  - dump_pre_spatial.
    unfold problem_40_spec.
    split.
    + intros _.
      reflexivity.
    + intros _.
      exists i, j, k.
      repeat split; try lia.
Qed.
