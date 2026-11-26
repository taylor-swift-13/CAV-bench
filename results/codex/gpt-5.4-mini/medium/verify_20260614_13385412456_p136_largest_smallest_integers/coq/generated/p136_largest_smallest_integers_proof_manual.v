Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
Import ListNotations.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260614_13385412456_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
Require Import p136_largest_smallest_integers.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_1 : p136_largest_smallest_integers_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state.
      rewrite Zsublist_nil by lia.
      split.
      * lia.
      * split.
        -- left. split; [lia|].
           intros x Hx. inversion Hx.
        -- left. split; [lia|].
           intros x Hx. inversion Hx.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hmin : minpos = 0) by lia.
      subst minpos.
      assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ [Znth i input_l 0]) by
        (rewrite (sublist_split 0 (i + 1) i input_l) by lia;
         rewrite (sublist_single 0 i input_l) by lia;
         reflexivity).
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in H6 |- *.
      rewrite Hsub.
      destruct H6 as [Hrng [Hneg Hpos]].
      assert (Hneg' : largest_negative_state (sublist 0 (i + 1) input_l) maxneg).
      {
        destruct Hneg as [[Hmax0 Hnone] | [Hmaxneg Hrest]].
        - left. split; [ exact Hmax0 | ].
          intros x Hx.
          rewrite Hsub in Hx.
          apply in_app_or in Hx.
          destruct Hx as [Hx_old | Hx_new].
          + now apply Hnone in Hx_old.
          + simpl in Hx_new. destruct Hx_new as [Hx_new | []]; subst; lia.
        - destruct Hrest as [Hmem Hle].
          right. split; [ exact Hmaxneg | ].
          assert (Hmem' : In maxneg (sublist 0 (i + 1) input_l)) by (rewrite Hsub; left; exact Hmem).
          exact Hmem'.
          intros x Hx Hxneg.
          rewrite Hsub in Hx.
          apply in_app_or in Hx.
          destruct Hx as [Hx_old | Hx_new].
          + now apply Hle; assumption.
          + simpl in Hx_new. destruct Hx_new as [Hx_new | []]; subst; lia.
      }
      assert (Hpos' : smallest_positive_state (sublist 0 (i + 1) input_l) (Znth i input_l 0)).
      {
        destruct Hpos as [[H0pos Hnonepos] | [Hpos0 Hrestpos]].
        - right. split; [ lia | ].
          assert (Hmempos' : In (Znth i input_l 0) (sublist 0 (i + 1) input_l)) by (rewrite Hsub; right; simpl; left; reflexivity).
          exact Hmempos'.
          intros x Hx Hxpos.
          rewrite Hsub in Hx.
          apply in_app_or in Hx.
          destruct Hx as [Hx_old | Hx_new].
          + now apply Hnonepos in Hx_old; exfalso; apply Hx_old; exact Hxpos.
          + simpl in Hx_new. destruct Hx_new as [Hx_new | []]; subst; lia.
        - exfalso. lia.
      }
      repeat split; try lia; try exact H5; try exact Hneg'; try exact Hpos'.
Qed.
