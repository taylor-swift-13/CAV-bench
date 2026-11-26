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
From SimpleC.EE.CAV.verify_20260609_221834v_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p128_prod_signs.
Local Open Scope sac.

Lemma proof_of_p128_prod_signs_safety_wit_7 : p128_prod_signs_safety_wit_7.
Proof.
  unfold p128_prod_signs_safety_wit_7.
  intros.
  entailer!.
  - assert (retval = next_abs) as -> by (unfold he_abs_spec in *; lia).
    lia.
  - assert (retval = next_abs) as -> by (unfold he_abs_spec in *; lia).
    exact H14.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_13 : p128_prod_signs_safety_wit_13.
Proof.
  unfold p128_prod_signs_safety_wit_13.
  intros.
  entailer!.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_17 : p128_prod_signs_safety_wit_17.
Proof.
  unfold p128_prod_signs_safety_wit_17.
  intros.
  entailer!.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  unfold p128_prod_signs_entail_wit_1.
  intros.
  entailer!.
  rewrite Zsublist_nil by lia.
  simpl.
  lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_1 : p128_prod_signs_entail_wit_2_1.
Proof.
  unfold p128_prod_signs_entail_wit_2_1.
  intros.
  eapply add_pure_split.
  - eapply derivable1_trans.
    + apply derivable1_andp_elim2.
    + apply IntArray.full_Zlength.
  - apply coq_prop_andp_left; intro Hlen.
    entailer!.
    unfold he_abs_spec in *.
    subst retval.
    assert (Hsplit : sublist 0 (i + 1) lv = sublist 0 i lv ++ sublist i (i + 1) lv).
    { rewrite sublist_split; lia. }
    rewrite Hsplit.
    rewrite sublist_single by lia.
    simpl.
    unfold he_sign.
    destruct (Znth i lv 0 <? 0) eqn:Hlt; try rewrite Z.ltb_lt in Hlt; try rewrite Z.ltb_ge in Hlt.
    + lia.
    + exfalso; lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_2 : p128_prod_signs_entail_wit_2_2.
Proof.
  unfold p128_prod_signs_entail_wit_2_2.
  intros.
  eapply add_pure_split.
  - eapply derivable1_trans.
    + apply derivable1_andp_elim2.
    + apply IntArray.full_Zlength.
  - apply coq_prop_andp_left; intro Hlen.
    entailer!.
    unfold he_abs_spec in *.
    subst retval.
    assert (Hsplit : sublist 0 (i + 1) lv = sublist 0 i lv ++ sublist i (i + 1) lv).
    { rewrite sublist_split; lia. }
    rewrite Hsplit.
    rewrite sublist_single by lia.
    simpl.
    unfold he_sign.
    destruct (Znth i lv 0 <? 0) eqn:Hlt; try rewrite Z.ltb_lt in Hlt; try rewrite Z.ltb_ge in Hlt.
    + exfalso; lia.
    + destruct (Znth i lv 0 =? 0) eqn:Heq; try rewrite Z.eqb_eq in Heq; try rewrite Z.eqb_neq in Heq; lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_3 : p128_prod_signs_entail_wit_2_3.
Proof.
  unfold p128_prod_signs_entail_wit_2_3.
  intros.
  eapply add_pure_split.
  - eapply derivable1_trans.
    + apply derivable1_andp_elim2.
    + apply IntArray.full_Zlength.
  - apply coq_prop_andp_left; intro Hlen.
    entailer!.
    unfold he_abs_spec in *.
    subst retval.
    assert (Hsplit : sublist 0 (i + 1) lv = sublist 0 i lv ++ sublist i (i + 1) lv).
    { rewrite sublist_split; lia. }
    rewrite Hsplit.
    rewrite sublist_single by lia.
    simpl.
    unfold he_sign.
    destruct (Znth i lv 0 <? 0) eqn:Hlt; try rewrite Z.ltb_lt in Hlt; try rewrite Z.ltb_ge in Hlt.
    + exfalso; lia.
    + destruct (Znth i lv 0 =? 0) eqn:Heq; try rewrite Z.eqb_eq in Heq; try rewrite Z.eqb_neq in Heq; lia.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Proof.
  unfold p128_prod_signs_return_wit_1.
  intros.
  eapply add_pure_split.
  - eapply derivable1_trans.
    + apply derivable1_andp_elim2.
    + apply IntArray.full_Zlength.
  - apply coq_prop_andp_left; intro Hlen.
    entailer!.
    unfold problem_128_spec.
    right.
    split.
    + intro Hnil.
      subst.
      simpl in Hlen.
      lia.
    + assert (Hi : i = Zlength lv) by lia.
      rewrite (sublist_self lv i) in H7 by exact Hi.
      rewrite (sublist_self lv i) in H8 by exact Hi.
      lia.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  unfold p128_prod_signs_return_wit_2.
  intros.
  eapply add_pure_split.
  - eapply derivable1_trans.
    + apply derivable1_andp_elim2.
    + apply IntArray.full_Zlength.
  - apply coq_prop_andp_left; intro Hlen.
    entailer!.
    unfold problem_128_spec.
    left.
    split.
    + destruct lv; simpl in H; try lia; reflexivity.
    + lia.
Qed.

Lemma proof_of_p128_prod_signs_partial_solve_wit_2_pure : p128_prod_signs_partial_solve_wit_2_pure.
Proof.
  unfold p128_prod_signs_partial_solve_wit_2_pure.
  intros.
  entailer!.
  unfold he_abs_spec in *.
  subst.
  lia.
Qed.
