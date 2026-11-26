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
From SimpleC.EE.CAV.verify_20260630_15332010827_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p128_prod_signs.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_128_spec.
    destruct input_l as [| x xs]; simpl.
    + reflexivity.
    + rewrite Zlength_cons in H2.
      pose proof (Zlength_nonneg xs).
      lia.
Qed. 

Lemma proof_of_p128_prod_signs_entail_wit_2 : p128_prod_signs_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix.
    rewrite Zsublist_nil by lia.
    simpl.
    lia.
Qed. 

Lemma proof_of_p128_prod_signs_entail_wit_3 : p128_prod_signs_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + destruct H4 as [Hrange _].
      pose proof (Hrange i ltac:(lia)) as Hr.
      lia.
    + destruct H4 as [Hrange _].
      pose proof (Hrange i ltac:(lia)) as Hr.
      lia.
Qed. 

Lemma proof_of_p128_prod_signs_entail_wit_4 : p128_prod_signs_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite H.
    destruct H4 as [_ Hsum].
    unfold prod_signs_prefix in H10.
    destruct H10 as [Hi [Hsum_i Hprod_i]].
    pose proof (Hsum (i + 1) ltac:(lia)) as Hnext.
    unfold sum_abs_prefix in Hnext.
    unfold sum_abs_prefix in Hsum_i.
    assert (sublist 0 (i + 1) input_l =
            sublist 0 i input_l ++ (Znth i input_l 0 :: nil)) as Hsplit.
    {
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    }
    rewrite Hsplit in Hnext.
    rewrite map_app in Hnext.
    simpl in Hnext.
    rewrite <- H7 in Hnext.
    assert (forall l a,
              fold_right Z.add 0 (l ++ a :: nil) =
              fold_right Z.add 0 l + a) as Hfold_app_single.
    {
      intros l a.
      induction l; simpl; lia.
    }
    rewrite Hfold_app_single in Hnext.
    rewrite <- Hsum_i in Hnext.
    lia.
Qed. 

Lemma proof_of_p128_prod_signs_entail_wit_5_1 : p128_prod_signs_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold prod_signs_prefix in *.
    destruct H13 as [Hi [Hsum_i Hprod_i]].
    unfold sum_abs_prefix, prod_sgn_prefix in *.
    split; [lia | split].
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ (Znth i input_l 0 :: nil)) as Hsplit.
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      rewrite Hsplit.
      rewrite map_app.
      simpl.
      rewrite <- H8.
      assert (forall l a,
                fold_right Z.add 0 (l ++ a :: nil) =
                fold_right Z.add 0 l + a) as Hfold_app_single.
      {
        intros l a.
        induction l; simpl; lia.
      }
      rewrite Hfold_app_single.
      rewrite <- Hsum_i.
      lia.
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ (Znth i input_l 0 :: nil)) as Hsplit.
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      rewrite Hsplit.
      rewrite map_app.
      simpl.
      rewrite <- H8.
      rewrite (Z.sgn_neg current) by lia.
      assert (forall (l : list Z) (a : Z),
                fold_right Z.mul 1 (l ++ a :: nil) =
                fold_right Z.mul 1 l * a) as Hfold_app_single.
      {
        intros l a.
        induction l; simpl.
        - rewrite Z.mul_1_r.
          destruct a; reflexivity.
        - rewrite IHl.
          rewrite Z.mul_assoc.
          reflexivity.
      }
      rewrite Hfold_app_single.
      rewrite <- Hprod_i.
      nia.
Qed. 

Lemma proof_of_p128_prod_signs_entail_wit_5_2 : p128_prod_signs_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold prod_signs_prefix in *.
    destruct H13 as [Hi [Hsum_i Hprod_i]].
    unfold sum_abs_prefix, prod_sgn_prefix in *.
    split; [lia | split].
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ (Znth i input_l 0 :: nil)) as Hsplit.
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      rewrite Hsplit.
      rewrite map_app.
      simpl.
      rewrite <- H8.
      assert (forall l a,
                fold_right Z.add 0 (l ++ a :: nil) =
                fold_right Z.add 0 l + a) as Hfold_app_single.
      {
        intros l a.
        induction l; simpl; lia.
      }
      rewrite Hfold_app_single.
      rewrite <- Hsum_i.
      lia.
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ (Znth i input_l 0 :: nil)) as Hsplit.
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      rewrite Hsplit.
      rewrite map_app.
      simpl.
      rewrite <- H8.
      rewrite (Z.sgn_pos current) by lia.
      assert (forall (l : list Z) (a : Z),
                fold_right Z.mul 1 (l ++ a :: nil) =
                fold_right Z.mul 1 l * a) as Hfold_app_single.
      {
        intros l a.
        induction l; simpl.
        - rewrite Z.mul_1_r.
          destruct a; reflexivity.
        - rewrite IHl.
          rewrite Z.mul_assoc.
          reflexivity.
      }
      rewrite Hfold_app_single.
      rewrite <- Hprod_i.
      nia.
Qed. 

Lemma proof_of_p128_prod_signs_entail_wit_5_3 : p128_prod_signs_entail_wit_5_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold prod_signs_prefix in *.
    destruct H13 as [Hi [Hsum_i Hprod_i]].
    unfold sum_abs_prefix, prod_sgn_prefix in *.
    split; [lia | split].
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ (Znth i input_l 0 :: nil)) as Hsplit.
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      rewrite Hsplit.
      rewrite map_app.
      simpl.
      rewrite <- H8.
      assert (forall l a,
                fold_right Z.add 0 (l ++ a :: nil) =
                fold_right Z.add 0 l + a) as Hfold_app_single.
      {
        intros l a.
        induction l; simpl; lia.
      }
      rewrite Hfold_app_single.
      rewrite <- Hsum_i.
      rewrite H0.
      rewrite Z.abs_0.
      lia.
    + assert (sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ (Znth i input_l 0 :: nil)) as Hsplit.
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      rewrite Hsplit.
      rewrite map_app.
      simpl.
      rewrite <- H8.
      rewrite (Z.sgn_null current) by lia.
      assert (forall (l : list Z) (a : Z),
                fold_right Z.mul 1 (l ++ a :: nil) =
                fold_right Z.mul 1 l * a) as Hfold_app_single.
      {
        intros l a.
        induction l; simpl.
        - rewrite Z.mul_1_r.
          destruct a; reflexivity.
        - rewrite IHl.
          rewrite Z.mul_assoc.
          reflexivity.
      }
      rewrite Hfold_app_single.
      nia.
Qed. 

Lemma proof_of_p128_prod_signs_entail_wit_7 : p128_prod_signs_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - assert (Hi_end : i = arr_size_pre) by lia.
    split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite <- Hi_end.
      assumption.
    + nia.
    + nia.
    + rewrite Hi_end in H7.
      unfold prod_signs_prefix in H7.
      destruct H7 as [Hprefix_bounds [Hsum_prefix Hprod_prefix]].
      unfold sum_abs_prefix, prod_sgn_prefix in Hsum_prefix, Hprod_prefix.
      rewrite H2 in Hsum_prefix, Hprod_prefix.
      rewrite (sublist_self input_l (Zlength input_l)) in Hsum_prefix by reflexivity.
      rewrite (sublist_self input_l (Zlength input_l)) in Hprod_prefix by reflexivity.
      unfold problem_128_spec.
      destruct input_l as [| x xs].
      * rewrite Zlength_nil in H2.
        lia.
      * change (Some (sum * prods) =
                Some
                  (fold_right Z.add 0 (map Z.abs (x :: xs)) *
                   fold_right Z.mul 1 (map Z.sgn (x :: xs)))).
        rewrite <- Hsum_prefix.
        rewrite <- Hprod_prefix.
        reflexivity.
Qed. 
