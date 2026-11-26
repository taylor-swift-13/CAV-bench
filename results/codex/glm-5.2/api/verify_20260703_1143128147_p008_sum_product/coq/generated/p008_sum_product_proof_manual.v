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
From SimpleC.EE.CAV.verify_20260703_1143128147_p008_sum_product Require Import p008_sum_product_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p008_sum_product.
Local Open Scope sac.

Lemma proof_of_p008_sum_product_safety_wit_5 : p008_sum_product_safety_wit_5.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  + dump_pre_spatial.
    assert (Hstep : prefix_sum lv (i + 1) = prefix_sum lv i + Znth i lv 0).
    { unfold prefix_sum.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl. lia. }
    rewrite <- H7 in Hstep.
    assert (Hle : 0 <= i + 1 <= numbers_size0) by lia.
    specialize (H4 (i + 1) Hle).
    destruct H4 as [[Hs1 Hs2] [Hp1 Hp2]].
    lia.
  + dump_pre_spatial.
    assert (Hstep : prefix_sum lv (i + 1) = prefix_sum lv i + Znth i lv 0).
    { unfold prefix_sum.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl. lia. }
    rewrite <- H7 in Hstep.
    assert (Hle : 0 <= i + 1 <= numbers_size0) by lia.
    specialize (H4 (i + 1) Hle).
    destruct H4 as [[Hs1 Hs2] [Hp1 Hp2]].
    lia.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  + dump_pre_spatial.
    assert (Hstep : prefix_product lv (i + 1) = prefix_product lv i * Znth i lv 0).
    { unfold prefix_product.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl. lia. }
    rewrite <- H8 in Hstep.
    assert (Hle : 0 <= i + 1 <= numbers_size0) by lia.
    specialize (H4 (i + 1) Hle).
    destruct H4 as [[Hs1 Hs2] [Hp1 Hp2]].
    lia.
  + dump_pre_spatial.
    assert (Hstep : prefix_product lv (i + 1) = prefix_product lv i * Znth i lv 0).
    { unfold prefix_product.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl. lia. }
    rewrite <- H8 in Hstep.
    assert (Hle : 0 <= i + 1 <= numbers_size0) by lia.
    specialize (H4 (i + 1) Hle).
    destruct H4 as [[Hs1 Hs2] [Hp1 Hp2]].
    lia.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite H0. rewrite H1.
    cancel (IntArray.undef_full retval 2).
    cancel (IntArray.full numbers0 numbers_size0 lv).
    apply derivable1_sepcon_comm.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold prefix_sum.
      assert (Hnil : sublist 0 0 lv = nil) by (unfold sublist; simpl; reflexivity).
      rewrite Hnil. simpl. reflexivity.
    + unfold prefix_product.
      assert (Hnil : sublist 0 0 lv = nil) by (unfold sublist; simpl; reflexivity).
      rewrite Hnil. simpl. reflexivity.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.undef_full out 2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + assert (Hstep : prefix_sum lv (i + 1) = prefix_sum lv i + Znth i lv 0).
      { unfold prefix_sum.
        rewrite (sublist_split 0 (i + 1) i lv) by lia.
        rewrite fold_left_app.
        rewrite (sublist_single 0 i lv) by lia.
        simpl. lia. }
      rewrite <- H7 in Hstep.
      lia.
    + assert (Hstep : prefix_product lv (i + 1) = prefix_product lv i * Znth i lv 0).
      { unfold prefix_product.
        rewrite (sublist_split 0 (i + 1) i lv) by lia.
        rewrite fold_left_app.
        rewrite (sublist_single 0 i lv) by lia.
        simpl. lia. }
      rewrite <- H8 in Hstep.
      lia.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  apply exp_exp_right.
  exists sum.
  apply exp_exp_right.
  exists product.
  split_pure_spatial.
  - intros m Hsp.
    destruct Hsp as [ma [mb [Hjoin [Hfull Hcells]]]].
    exists ma, mb.
    split.
    + exact Hjoin.
    + split.
      * exact Hfull.
      * apply (proj2 (IntArray.full_unfold out 2 (product :: nil) sum)).
        destruct Hcells as [m1 [m2 [Hjoin2 [Hc1 Hc0]]]].
        exists m2, m1.
        split.
        -- apply join_comm. exact Hjoin2.
        -- split.
           ++ exact Hc0.
           ++ apply (proj2 (IntArray.seg_0_shift out 1 2 (product :: nil))).
              apply IntArray.full_to_seg.
              apply (proj2 (IntArray.full_unfold (out + 1 * sizeof(INT)) 1 nil product)).
              assert (Hce : ((out + 1 * sizeof(INT)) # Int |-> product ** emp) m1).
              { apply (derivable1_sepcon_emp_r _ m1). exact Hc1. }
              destruct Hce as [m1a [m1b [Hj2 [Hc Hemp]]]].
              exists m1a, m1b.
              split.
              ** exact Hj2.
              ** split.
                 *** replace (out + 1 * sizeof(INT) + 0 * sizeof(INT)) with (out + 1 * sizeof(INT)) by ring.
                     exact Hc.
                 *** apply (proj2 (IntArray.seg_empty (out + 1 * sizeof(INT)) 1 1)).
                     split.
                     **** reflexivity.
                     **** exact Hemp.
  - split_pures; dump_pre_spatial; try assumption.
    + unfold problem_8_spec. split.
      * assert (Hsum : sum = fold_left Z.add lv 0).
        { assert (Hi : i = numbers_size0) by lia.
          rewrite H7. rewrite Hi. rewrite <- Hlen.
          unfold prefix_sum. rewrite Zlength_correct.
          unfold sublist. simpl.
          rewrite firstn_all2 by lia. reflexivity. }
        exact Hsum.
      * assert (Hprod : product = fold_left Z.mul lv 1).
        { assert (Hi : i = numbers_size0) by lia.
          rewrite H8. rewrite Hi. rewrite <- Hlen.
          unfold prefix_product. rewrite Zlength_correct.
          unfold sublist. simpl.
          rewrite firstn_all2 by lia. reflexivity. }
        exact Hprod.
Qed.
