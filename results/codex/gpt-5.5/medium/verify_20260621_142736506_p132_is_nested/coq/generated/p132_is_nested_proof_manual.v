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
From SimpleC.EE.CAV.verify_20260621_142736506_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge p132_is_nested.
Local Open Scope sac.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  subst.
  entailer!.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_2 : p132_is_nested_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  rewrite app_Znth1; lia.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_3_1 : p132_is_nested_entail_wit_3_1.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (Hstep: subseq_state_prefix (i + 1) l =
                 subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    unfold subseq_state_prefix, Znth.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hfirstn: forall n (l0: list Z), (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ (nth n l0 0 :: nil)).
    {
      induction n; intros [| a t] Hlt; simpl in *; try lia; auto.
      rewrite IHn by lia. reflexivity.
    }
    rewrite Hfirstn by
      (match goal with Hlt: i < Zlength l |- _ =>
         rewrite Zlength_correct in Hlt; lia
       end).
    assert (Happ: forall st xs x,
      subseq_state_list st (xs ++ x :: nil) =
      subseq_step (subseq_state_list st xs) x).
    {
      intros st xs. revert st. induction xs; intros; simpl; auto.
    }
    rewrite Happ. reflexivity.
  }
  rewrite Hstep.
  match goal with H: _ = subseq_state_prefix i l |- _ => rewrite <- H end.
  replace (Znth i l 0) with 91 by lia.
  unfold subseq_step. reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_3_2 : p132_is_nested_entail_wit_3_2.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (Hstep: subseq_state_prefix (i + 1) l =
                 subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    unfold subseq_state_prefix, Znth.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hfirstn: forall n (l0: list Z), (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ (nth n l0 0 :: nil)).
    {
      induction n; intros [| a t] Hlt; simpl in *; try lia; auto.
      rewrite IHn by lia. reflexivity.
    }
    rewrite Hfirstn by
      (match goal with Hlt: i < Zlength l |- _ =>
         rewrite Zlength_correct in Hlt; lia
       end).
    assert (Happ: forall st xs x,
      subseq_state_list st (xs ++ x :: nil) =
      subseq_step (subseq_state_list st xs) x).
    {
      intros st xs. revert st. induction xs; intros; simpl; auto.
    }
    rewrite Happ. reflexivity.
  }
  rewrite Hstep.
  match goal with H: _ = subseq_state_prefix i l |- _ => rewrite <- H end.
  unfold subseq_step.
  destruct (Z.eqb (Znth i l 0) 91) eqn:Heqchr; auto.
  apply Z.eqb_eq in Heqchr. contradiction.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_3_3 : p132_is_nested_entail_wit_3_3.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (Hstep: subseq_state_prefix (i + 1) l =
                 subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    unfold subseq_state_prefix, Znth.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hfirstn: forall n (l0: list Z), (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ (nth n l0 0 :: nil)).
    {
      induction n; intros [| a t] Hlt; simpl in *; try lia; auto.
      rewrite IHn by lia. reflexivity.
    }
    rewrite Hfirstn by
      (match goal with Hlt: i < Zlength l |- _ =>
         rewrite Zlength_correct in Hlt; lia
       end).
    assert (Happ: forall st xs x,
      subseq_state_list st (xs ++ x :: nil) =
      subseq_step (subseq_state_list st xs) x).
    {
      intros st xs. revert st. induction xs; intros; simpl; auto.
    }
    rewrite Happ. reflexivity.
  }
  rewrite Hstep.
  match goal with H: _ = subseq_state_prefix i l |- _ => rewrite <- H end.
  replace (Znth i l 0) with 91 by lia.
  unfold subseq_step. reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_3_4 : p132_is_nested_entail_wit_3_4.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (Hstep: subseq_state_prefix (i + 1) l =
                 subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    unfold subseq_state_prefix, Znth.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hfirstn: forall n (l0: list Z), (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ (nth n l0 0 :: nil)).
    {
      induction n; intros [| a t] Hlt; simpl in *; try lia; auto.
      rewrite IHn by lia. reflexivity.
    }
    rewrite Hfirstn by
      (match goal with Hlt: i < Zlength l |- _ =>
         rewrite Zlength_correct in Hlt; lia
       end).
    assert (Happ: forall st xs x,
      subseq_state_list st (xs ++ x :: nil) =
      subseq_step (subseq_state_list st xs) x).
    {
      intros st xs. revert st. induction xs; intros; simpl; auto.
    }
    rewrite Happ. reflexivity.
  }
  rewrite Hstep.
  match goal with H: _ = subseq_state_prefix i l |- _ => rewrite <- H end.
  unfold subseq_step.
  destruct (Z.eqb (Znth i l 0) 91) eqn:Heqchr; auto.
  apply Z.eqb_eq in Heqchr. contradiction.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_3_5 : p132_is_nested_entail_wit_3_5.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (Hstep: subseq_state_prefix (i + 1) l =
                 subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    unfold subseq_state_prefix, Znth.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hfirstn: forall n (l0: list Z), (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ (nth n l0 0 :: nil)).
    {
      induction n; intros [| a t] Hlt; simpl in *; try lia; auto.
      rewrite IHn by lia. reflexivity.
    }
    rewrite Hfirstn by
      (match goal with Hlt: i < Zlength l |- _ =>
         rewrite Zlength_correct in Hlt; lia
       end).
    assert (Happ: forall st xs x,
      subseq_state_list st (xs ++ x :: nil) =
      subseq_step (subseq_state_list st xs) x).
    {
      intros st xs. revert st. induction xs; intros; simpl; auto.
    }
    rewrite Happ. reflexivity.
  }
  rewrite Hstep.
  match goal with H: _ = subseq_state_prefix i l |- _ => rewrite <- H end.
  replace (Znth i l 0) with 93 by lia.
  unfold subseq_step. reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_3_6 : p132_is_nested_entail_wit_3_6.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (Hstep: subseq_state_prefix (i + 1) l =
                 subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    unfold subseq_state_prefix, Znth.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hfirstn: forall n (l0: list Z), (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ (nth n l0 0 :: nil)).
    {
      induction n; intros [| a t] Hlt; simpl in *; try lia; auto.
      rewrite IHn by lia. reflexivity.
    }
    rewrite Hfirstn by
      (match goal with Hlt: i < Zlength l |- _ =>
         rewrite Zlength_correct in Hlt; lia
       end).
    assert (Happ: forall st xs x,
      subseq_state_list st (xs ++ x :: nil) =
      subseq_step (subseq_state_list st xs) x).
    {
      intros st xs. revert st. induction xs; intros; simpl; auto.
    }
    rewrite Happ. reflexivity.
  }
  rewrite Hstep.
  match goal with H: _ = subseq_state_prefix i l |- _ => rewrite <- H end.
  unfold subseq_step.
  destruct (Z.eqb (Znth i l 0) 93) eqn:Heqchr; auto.
  apply Z.eqb_eq in Heqchr. contradiction.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_3_7 : p132_is_nested_entail_wit_3_7.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (Hstep: subseq_state_prefix (i + 1) l =
                 subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    unfold subseq_state_prefix, Znth.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hfirstn: forall n (l0: list Z), (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ (nth n l0 0 :: nil)).
    {
      induction n; intros [| a t] Hlt; simpl in *; try lia; auto.
      rewrite IHn by lia. reflexivity.
    }
    rewrite Hfirstn by
      (match goal with Hlt: i < Zlength l |- _ =>
         rewrite Zlength_correct in Hlt; lia
       end).
    assert (Happ: forall st xs x,
      subseq_state_list st (xs ++ x :: nil) =
      subseq_step (subseq_state_list st xs) x).
    {
      intros st xs. revert st. induction xs; intros; simpl; auto.
    }
    rewrite Happ. reflexivity.
  }
  rewrite Hstep.
  match goal with H: _ = subseq_state_prefix i l |- _ => rewrite <- H end.
  replace (Znth i l 0) with 93 by lia.
  unfold subseq_step. reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_3_8 : p132_is_nested_entail_wit_3_8.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (Hstep: subseq_state_prefix (i + 1) l =
                 subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    unfold subseq_state_prefix, Znth.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hfirstn: forall n (l0: list Z), (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ (nth n l0 0 :: nil)).
    {
      induction n; intros [| a t] Hlt; simpl in *; try lia; auto.
      rewrite IHn by lia. reflexivity.
    }
    rewrite Hfirstn by
      (match goal with Hlt: i < Zlength l |- _ =>
         rewrite Zlength_correct in Hlt; lia
       end).
    assert (Happ: forall st xs x,
      subseq_state_list st (xs ++ x :: nil) =
      subseq_step (subseq_state_list st xs) x).
    {
      intros st xs. revert st. induction xs; intros; simpl; auto.
    }
    rewrite Happ. reflexivity.
  }
  rewrite Hstep.
  match goal with H: _ = subseq_state_prefix i l |- _ => rewrite <- H end.
  unfold subseq_step.
  destruct (Z.eqb (Znth i l 0) 93) eqn:Heqchr; auto.
  apply Z.eqb_eq in Heqchr. contradiction.
Qed. 

Lemma proof_of_p132_is_nested_entail_wit_3_9 : p132_is_nested_entail_wit_3_9.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (Hprefix4: subseq_state_prefix i l = 4) by lia.
  assert (Hstep: subseq_state_prefix (i + 1) l =
                 subseq_step (subseq_state_prefix i l) (Znth i l 0)).
  {
    unfold subseq_state_prefix, Znth.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hfirstn: forall n (l0: list Z), (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ (nth n l0 0 :: nil)).
    {
      induction n; intros [| a t] Hlt; simpl in *; try lia; auto.
      rewrite IHn by lia. reflexivity.
    }
    rewrite Hfirstn by
      (match goal with Hlt: i < Zlength l |- _ =>
         rewrite Zlength_correct in Hlt; lia
       end).
    assert (Happ: forall st xs x,
      subseq_state_list st (xs ++ x :: nil) =
      subseq_step (subseq_state_list st xs) x).
    {
      intros st xs. revert st. induction xs; intros; simpl; auto.
    }
    rewrite Happ. reflexivity.
  }
  rewrite Hstep. rewrite Hprefix4.
  unfold subseq_step. reflexivity.
Qed. 

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (i = Zlength l) by lia.
  subst i.
  assert (Hprefix: subseq_state_prefix (Zlength l) l = subseq_state_list 0 l).
  {
    unfold subseq_state_prefix.
    replace (Z.to_nat (Zlength l)) with (length l)
      by (rewrite Zlength_correct; lia).
    rewrite firstn_all. reflexivity.
  }
  unfold problem_132_spec, bool_of.
  split; intro Hspec.
  - inversion Hspec.
  - rewrite <- Hprefix in Hspec. lia.
Qed. 

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  subst.
  entailer!.
  assert (i = Zlength l) by lia.
  subst i.
  assert (Hprefix: subseq_state_prefix (Zlength l) l = subseq_state_list 0 l).
  {
    unfold subseq_state_prefix.
    replace (Z.to_nat (Zlength l)) with (length l)
      by (rewrite Zlength_correct; lia).
    rewrite firstn_all. reflexivity.
  }
  unfold problem_132_spec, bool_of.
  split; intro Hspec; auto.
  match goal with H: _ = subseq_state_prefix (Zlength l) l |- _ =>
    rewrite Hprefix in H; lia
  end.
Qed. 
