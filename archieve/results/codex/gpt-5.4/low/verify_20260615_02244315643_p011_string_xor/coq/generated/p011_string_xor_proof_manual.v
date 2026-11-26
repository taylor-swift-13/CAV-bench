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
From SimpleC.EE.CAV.verify_20260615_02244315643_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

From SimpleC.EE.QCP_demos_LLM Require Import array_cases_proof_manual.

Lemma proof_of_p011_string_xor_entail_wit_1_1 : p011_string_xor_entail_wit_1_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  subst retval_2 retval_3.
  destruct (Z_lt_ge_dec nb na) as [Hlt | Hge].
  - left.
    exists (Znth nb l 0). exists (sublist 0 nb l). exists (@nil Z).
    split.
    + replace (app (@nil Z) (app (sublist 0 nb l) (Znth nb l 0 :: nil))) with l.
      * cancel.
      * rewrite app_nil_l.
        rewrite (sublist_split 0 (nb + 1) nb l) by lia.
        rewrite (sublist_single nb (nb + 1) l) by (rewrite Hlen; lia).
        reflexivity.
    + repeat split; dump_pre_spatial; try lia.
  - right.
    exists (Znth na l 0). exists (sublist 0 na l). exists (@nil Z).
    split.
    + replace (app (@nil Z) (app (sublist 0 na l) (Znth na l 0 :: nil))) with l.
      * cancel.
      * rewrite app_nil_l.
        rewrite (sublist_split 0 (na + 1) na l) by lia.
        rewrite (sublist_single na (na + 1) l) by (rewrite Hlen; lia).
        reflexivity.
    + repeat split; dump_pre_spatial; try lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_1_2 : p011_string_xor_entail_wit_1_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  subst retval_2 retval_3.
  right.
  exists (Znth na l 0). exists (sublist 0 na l). exists (@nil Z).
  split.
  - replace (app (@nil Z) (app (sublist 0 na l) (Znth na l 0 :: nil))) with l.
    + cancel.
    + rewrite app_nil_l.
      rewrite (sublist_split 0 (na + 1) na l) by lia.
      rewrite (sublist_single na (na + 1) l) by (rewrite Hlen; lia).
      reflexivity.
  - repeat split; dump_pre_spatial; try lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  destruct l_rest_2 as [|x l_rest].
  - simpl in H6. lia.
  - left.
    exists last_2. exists l_rest. exists (out_l_2 ++ 48 :: nil).
    split.
    + replace (app (out_l_2 ++ 48 :: nil) (app l_rest (last_2 :: nil)))
        with (replace_Znth i 48 (app out_l_2 (app (x :: l_rest) (last_2 :: nil)))).
      * cancel (CharArray.full output (nb + 1)
          (replace_Znth i 48 (app out_l_2 (app (x :: l_rest) (last_2 :: nil))))).
        cancel (CharArray.full a_pre (na + 1) (app l1 (0 :: nil))).
        cancel (CharArray.full b_pre (nb + 1) (app l2 (0 :: nil))).
        cancel.
      * rewrite app_assoc.
        rewrite <- app_assoc.
        rewrite <- replace_Znth_boundary_local.
        reflexivity.
    + repeat split; dump_pre_spatial; try lia.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt|Hge].
      * specialize (H8 k). firstorder.
      * assert (k = i) by lia. subst k.
        left. split; auto.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  destruct l_rest_2 as [|x l_rest].
  - simpl in H6. lia.
  - right.
    exists last_2. exists l_rest. exists (out_l_2 ++ 48 :: nil).
    split.
    + replace (app (out_l_2 ++ 48 :: nil) (app l_rest (last_2 :: nil)))
        with (replace_Znth i 48 (app out_l_2 (app (x :: l_rest) (last_2 :: nil)))).
      * cancel (CharArray.full output (na + 1)
          (replace_Znth i 48 (app out_l_2 (app (x :: l_rest) (last_2 :: nil))))).
        cancel (CharArray.full a_pre (na + 1) (app l1 (0 :: nil))).
        cancel (CharArray.full b_pre (nb + 1) (app l2 (0 :: nil))).
        cancel.
      * rewrite app_assoc.
        rewrite <- app_assoc.
        rewrite <- replace_Znth_boundary_local.
        reflexivity.
    + repeat split; dump_pre_spatial; try lia.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt|Hge].
      * specialize (H8 k). firstorder.
      * assert (k = i) by lia. subst k.
        left. split; auto.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_3 : p011_string_xor_entail_wit_2_3.
Proof.
  pre_process.
  destruct l_rest_2 as [|x l_rest].
  - simpl in H6. lia.
  - left.
    exists last_2. exists l_rest. exists (out_l_2 ++ 49 :: nil).
    split.
    + replace (app (out_l_2 ++ 49 :: nil) (app l_rest (last_2 :: nil)))
        with (replace_Znth i 49 (app out_l_2 (app (x :: l_rest) (last_2 :: nil)))).
      * cancel (CharArray.full output (nb + 1)
          (replace_Znth i 49 (app out_l_2 (app (x :: l_rest) (last_2 :: nil))))).
        cancel (CharArray.full a_pre (na + 1) (app l1 (0 :: nil))).
        cancel (CharArray.full b_pre (nb + 1) (app l2 (0 :: nil))).
        cancel.
      * rewrite app_assoc.
        rewrite <- app_assoc.
        rewrite <- replace_Znth_boundary_local.
        reflexivity.
    + repeat split; dump_pre_spatial; try lia.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt|Hge].
      * specialize (H8 k). firstorder.
      * assert (k = i) by lia. subst k.
        right. split; auto.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_4 : p011_string_xor_entail_wit_2_4.
Proof.
  pre_process.
  destruct l_rest_2 as [|x l_rest].
  - simpl in H6. lia.
  - right.
    exists last_2. exists l_rest. exists (out_l_2 ++ 49 :: nil).
    split.
    + replace (app (out_l_2 ++ 49 :: nil) (app l_rest (last_2 :: nil)))
        with (replace_Znth i 49 (app out_l_2 (app (x :: l_rest) (last_2 :: nil)))).
      * cancel (CharArray.full output (na + 1)
          (replace_Znth i 49 (app out_l_2 (app (x :: l_rest) (last_2 :: nil))))).
        cancel (CharArray.full a_pre (na + 1) (app l1 (0 :: nil))).
        cancel (CharArray.full b_pre (nb + 1) (app l2 (0 :: nil))).
        cancel.
      * rewrite app_assoc.
        rewrite <- app_assoc.
        rewrite <- replace_Znth_boundary_local.
        reflexivity.
    + repeat split; dump_pre_spatial; try lia.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt|Hge].
      * specialize (H8 k). firstorder.
      * assert (k = i) by lia. subst k.
        right. split; auto.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = na) by lia.
  subst i.
  destruct l_rest as [|x l_rest'].
  - right.
    exists out_l_2. exists na.
    split.
    + replace (replace_Znth na 0 (app out_l_2 (app nil (last :: nil))))
        with (app out_l_2 (0 :: nil)).
      * cancel (CharArray.full output (na + 1) (app out_l_2 (0 :: nil))).
        cancel (CharArray.full a_pre (na + 1) (app l1 (0 :: nil))).
        cancel (CharArray.full b_pre (nb + 1) (app l2 (0 :: nil))).
      * rewrite app_nil_r.
        rewrite <- replace_Znth_boundary_local.
        reflexivity.
    + repeat split; dump_pre_spatial; try lia.
  - simpl in H5. lia.
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = nb) by lia.
  subst i.
  destruct l_rest as [|x l_rest'].
  - left.
    exists out_l_2. exists nb.
    split.
    + replace (replace_Znth nb 0 (app out_l_2 (app nil (last :: nil))))
        with (app out_l_2 (0 :: nil)).
      * cancel (CharArray.full output (nb + 1) (app out_l_2 (0 :: nil))).
        cancel (CharArray.full a_pre (na + 1) (app l1 (0 :: nil))).
        cancel (CharArray.full b_pre (nb + 1) (app l2 (0 :: nil))).
      * rewrite app_nil_r.
        rewrite <- replace_Znth_boundary_local.
        reflexivity.
    + repeat split; dump_pre_spatial; try lia.
  - simpl in H5. lia.
Qed.
