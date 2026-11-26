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
From SimpleC.EE.CAV.verify_20260620_1619336176_p034_unique Require Import p034_unique_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_3 : contains_entail_wit_3.
Proof.
  pre_process.
  destruct l2_2 as [| h t] eqn:E.
  - exfalso.
    rewrite app_nil_r in H1.
    rewrite H1 in H5.
    rewrite <- H2 in H5.
    lia.
  - assert (Heq1: sublist 0 (i + 1) (l1_2 ++ h :: t) = l1_2 ++ h :: nil).
    { rewrite H2.
      replace (Zlength l1_2 + 1) with (Zlength l1_2 + 1) by reflexivity.
      rewrite (sublist_split 0 (Zlength l1_2 + 1) (Zlength l1_2) (l1_2 ++ h :: t));
        [ | pose proof (Zlength_nonneg l1_2); lia | rewrite Zlength_app, Zlength_cons; pose proof (Zlength_nonneg t); lia ].
      rewrite (sublist_app_exact1 l1_2 (h :: t)).
      rewrite (sublist_single 0 (Zlength l1_2) (l1_2 ++ h :: t))
        by (pose proof (Zlength_nonneg l1_2); pose proof (Zlength_nonneg (h :: t));
            rewrite Zlength_app, Zlength_cons; pose proof (Zlength_nonneg t); lia).
      rewrite (app_Znth2 0 l1_2 (h :: t) (Zlength l1_2)) by lia.
      rewrite Z.sub_diag.
      simpl. reflexivity. }
    assert (Heq2: sublist (i + 1) n_pre (l1_2 ++ h :: t) = t).
    { rewrite H2.
      replace (Zlength l1_2 + 1) with (Zlength l1_2 + 1) by reflexivity.
      rewrite H5, H1.
      rewrite (sublist_split_app_r (Zlength l1_2 + 1) (Zlength (l1_2 ++ h :: t)) (Zlength l1_2) l1_2 (h :: t));
        [ | reflexivity | rewrite Zlength_app, Zlength_cons; pose proof (Zlength_nonneg t); lia ].
      replace (Zlength l1_2 + 1 - Zlength l1_2) with 1 by lia.
      replace (Zlength (l1_2 ++ h :: t) - Zlength l1_2) with (Zlength (h :: t))
        by (rewrite Zlength_app, Zlength_cons; pose proof (Zlength_nonneg t); lia).
      rewrite (sublist_cons2 1 (Zlength (h :: t)) h t)
        by (rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia).
      replace (Zlength (h :: t) - 1) with (Zlength t)
        by (rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia).
      rewrite (sublist_self t) by reflexivity.
      reflexivity. }
    Exists (l1_2 ++ h :: nil) t.
    split_pure_spatial.
    + sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre l1_2 (h :: t)).
      * dump_pre_spatial; lia.
      * sep_apply_l_atomic (IntArray.seg_split_to_seg a_pre 0 (i + 1) n_pre (l1_2 ++ h :: t)).
        -- dump_pre_spatial.
           rewrite H2, H5, H1, Zlength_app, Zlength_cons.
           pose proof (Zlength_nonneg t). lia.
        -- replace (i + 1 - 0) with (i + 1) by lia.
           replace (n_pre - 0) with n_pre by lia.
           rewrite Heq1, Heq2.
           cancel.
    + split_pures.
      * Show.
Admitted.
