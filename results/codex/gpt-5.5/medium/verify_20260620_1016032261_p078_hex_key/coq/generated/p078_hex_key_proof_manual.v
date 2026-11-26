Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260620_1016032261_p078_hex_key Require Import p078_hex_key_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p078_hex_key.
Local Open Scope sac.

Lemma proof_of_p078_hex_key_safety_wit_9 : p078_hex_key_safety_wit_9.
Proof.
  pre_process.
  assert (Hcount_bound : 0 <= count_prime_hex_upto i l <= i).
  {
    unfold count_prime_hex_upto.
    assert (Hlist_bound : forall xs : list Z, 0 <= count_prime_hex_list xs <= Zlength xs).
    {
      induction xs; simpl.
      - rewrite Zlength_nil. lia.
      - rewrite Zlength_cons. destruct (is_prime_hex a); lia.
    }
    pose proof (Hlist_bound (firstn (Z.to_nat i) l)).
    assert (Zlength (firstn (Z.to_nat i) l) <= i).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  apply split_pure_and_spatial_goals.
  - dump_pre_spatial. subst; lia.
  - dump_pre_spatial. subst; lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_11 : p078_hex_key_safety_wit_11.
Proof.
  pre_process.
  assert (Hcount_bound : 0 <= count_prime_hex_upto i l <= i).
  {
    unfold count_prime_hex_upto.
    assert (Hlist_bound : forall xs : list Z, 0 <= count_prime_hex_list xs <= Zlength xs).
    {
      induction xs; simpl.
      - rewrite Zlength_nil. lia.
      - rewrite Zlength_cons. destruct (is_prime_hex a); lia.
    }
    pose proof (Hlist_bound (firstn (Z.to_nat i) l)).
    assert (Zlength (firstn (Z.to_nat i) l) <= i).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  apply split_pure_and_spatial_goals.
  - dump_pre_spatial. subst; lia.
  - dump_pre_spatial. subst; lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_13 : p078_hex_key_safety_wit_13.
Proof.
  pre_process.
  assert (Hcount_bound : 0 <= count_prime_hex_upto i l <= i).
  {
    unfold count_prime_hex_upto.
    assert (Hlist_bound : forall xs : list Z, 0 <= count_prime_hex_list xs <= Zlength xs).
    {
      induction xs; simpl.
      - rewrite Zlength_nil. lia.
      - rewrite Zlength_cons. destruct (is_prime_hex a); lia.
    }
    pose proof (Hlist_bound (firstn (Z.to_nat i) l)).
    assert (Zlength (firstn (Z.to_nat i) l) <= i).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  apply split_pure_and_spatial_goals.
  - dump_pre_spatial. subst; lia.
  - dump_pre_spatial. subst; lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_15 : p078_hex_key_safety_wit_15.
Proof.
  pre_process.
  assert (Hcount_bound : 0 <= count_prime_hex_upto i l <= i).
  {
    unfold count_prime_hex_upto.
    assert (Hlist_bound : forall xs : list Z, 0 <= count_prime_hex_list xs <= Zlength xs).
    {
      induction xs; simpl.
      - rewrite Zlength_nil. lia.
      - rewrite Zlength_cons. destruct (is_prime_hex a); lia.
    }
    pose proof (Hlist_bound (firstn (Z.to_nat i) l)).
    assert (Zlength (firstn (Z.to_nat i) l) <= i).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  apply split_pure_and_spatial_goals.
  - dump_pre_spatial. subst; lia.
  - dump_pre_spatial. subst; lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_17 : p078_hex_key_safety_wit_17.
Proof.
  pre_process.
  assert (Hcount_bound : 0 <= count_prime_hex_upto i l <= i).
  {
    unfold count_prime_hex_upto.
    assert (Hlist_bound : forall xs : list Z, 0 <= count_prime_hex_list xs <= Zlength xs).
    {
      induction xs; simpl.
      - rewrite Zlength_nil. lia.
      - rewrite Zlength_cons. destruct (is_prime_hex a); lia.
    }
    pose proof (Hlist_bound (firstn (Z.to_nat i) l)).
    assert (Zlength (firstn (Z.to_nat i) l) <= i).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  apply split_pure_and_spatial_goals.
  - dump_pre_spatial. subst; lia.
  - dump_pre_spatial. subst; lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_19 : p078_hex_key_safety_wit_19.
Proof.
  pre_process.
  assert (Hcount_bound : 0 <= count_prime_hex_upto i l <= i).
  {
    unfold count_prime_hex_upto.
    assert (Hlist_bound : forall xs : list Z, 0 <= count_prime_hex_list xs <= Zlength xs).
    {
      induction xs; simpl.
      - rewrite Zlength_nil. lia.
      - rewrite Zlength_cons. destruct (is_prime_hex a); lia.
    }
    pose proof (Hlist_bound (firstn (Z.to_nat i) l)).
    assert (Zlength (firstn (Z.to_nat i) l) <= i).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  apply split_pure_and_spatial_goals.
  - dump_pre_spatial. subst; lia.
  - dump_pre_spatial. subst; lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_1 : p078_hex_key_entail_wit_2_1.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  assert (Hstep :
    count_prime_hex_upto (i + 1) l =
    count_prime_hex_upto i l +
    (if is_prime_hex (Znth i l 0) then 1 else 0)).
  {
    unfold count_prime_hex_upto.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
      - rewrite firstn_app.
        rewrite firstn_all2.
        + replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat.
          * simpl. reflexivity.
          * rewrite length_firstn. rewrite Zlength_correct in *. lia.
        + rewrite length_firstn. rewrite Zlength_correct in *. lia.
      - rewrite Zlength_correct in *. lia.
    }
    rewrite Hfirstn.
    assert (Happ_single :
      forall xs x,
        count_prime_hex_list (xs ++ x :: nil) =
        count_prime_hex_list xs + (if is_prime_hex x then 1 else 0)).
    {
      induction xs; intros; simpl.
      - lia.
      - rewrite IHxs. destruct (is_prime_hex a); lia.
    }
    rewrite Happ_single. reflexivity.
  }
  repeat apply split_pure_and_spatial_goals;
    try solve [dump_pre_spatial; subst; try assumption; try lia].
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial. subst. rewrite Hstep.
    unfold is_prime_hex. rewrite H. simpl. lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_2 : p078_hex_key_entail_wit_2_2.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  assert (Hstep :
    count_prime_hex_upto (i + 1) l =
    count_prime_hex_upto i l +
    (if is_prime_hex (Znth i l 0) then 1 else 0)).
  {
    unfold count_prime_hex_upto.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
      - rewrite firstn_app.
        rewrite firstn_all2.
        + replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat.
          * simpl. reflexivity.
          * rewrite length_firstn. rewrite Zlength_correct in *. lia.
        + rewrite length_firstn. rewrite Zlength_correct in *. lia.
      - rewrite Zlength_correct in *. lia.
    }
    rewrite Hfirstn.
    assert (Happ_single :
      forall xs x,
        count_prime_hex_list (xs ++ x :: nil) =
        count_prime_hex_list xs + (if is_prime_hex x then 1 else 0)).
    {
      induction xs; intros; simpl.
      - lia.
      - rewrite IHxs. destruct (is_prime_hex a); lia.
    }
    rewrite Happ_single. reflexivity.
  }
  repeat apply split_pure_and_spatial_goals;
    try solve [dump_pre_spatial; subst; try assumption; try lia].
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial. subst. rewrite Hstep.
    unfold is_prime_hex. rewrite H. simpl. lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_3 : p078_hex_key_entail_wit_2_3.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  assert (Hstep :
    count_prime_hex_upto (i + 1) l =
    count_prime_hex_upto i l +
    (if is_prime_hex (Znth i l 0) then 1 else 0)).
  {
    unfold count_prime_hex_upto.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
      - rewrite firstn_app.
        rewrite firstn_all2.
        + replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat.
          * simpl. reflexivity.
          * rewrite length_firstn. rewrite Zlength_correct in *. lia.
        + rewrite length_firstn. rewrite Zlength_correct in *. lia.
      - rewrite Zlength_correct in *. lia.
    }
    rewrite Hfirstn.
    assert (Happ_single :
      forall xs x,
        count_prime_hex_list (xs ++ x :: nil) =
        count_prime_hex_list xs + (if is_prime_hex x then 1 else 0)).
    {
      induction xs; intros; simpl.
      - lia.
      - rewrite IHxs. destruct (is_prime_hex a); lia.
    }
    rewrite Happ_single. reflexivity.
  }
  repeat apply split_pure_and_spatial_goals;
    try solve [dump_pre_spatial; subst; try assumption; try lia].
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial. subst. rewrite Hstep.
    unfold is_prime_hex. rewrite H. simpl. lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_4 : p078_hex_key_entail_wit_2_4.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  assert (Hstep :
    count_prime_hex_upto (i + 1) l =
    count_prime_hex_upto i l +
    (if is_prime_hex (Znth i l 0) then 1 else 0)).
  {
    unfold count_prime_hex_upto.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
      - rewrite firstn_app.
        rewrite firstn_all2.
        + replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat.
          * simpl. reflexivity.
          * rewrite length_firstn. rewrite Zlength_correct in *. lia.
        + rewrite length_firstn. rewrite Zlength_correct in *. lia.
      - rewrite Zlength_correct in *. lia.
    }
    rewrite Hfirstn.
    assert (Happ_single :
      forall xs x,
        count_prime_hex_list (xs ++ x :: nil) =
        count_prime_hex_list xs + (if is_prime_hex x then 1 else 0)).
    {
      induction xs; intros; simpl.
      - lia.
      - rewrite IHxs. destruct (is_prime_hex a); lia.
    }
    rewrite Happ_single. reflexivity.
  }
  repeat apply split_pure_and_spatial_goals;
    try solve [dump_pre_spatial; subst; try assumption; try lia].
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial. subst. rewrite Hstep.
    unfold is_prime_hex. rewrite H. simpl. lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_5 : p078_hex_key_entail_wit_2_5.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  assert (Hstep :
    count_prime_hex_upto (i + 1) l =
    count_prime_hex_upto i l +
    (if is_prime_hex (Znth i l 0) then 1 else 0)).
  {
    unfold count_prime_hex_upto.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
      - rewrite firstn_app.
        rewrite firstn_all2.
        + replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat.
          * simpl. reflexivity.
          * rewrite length_firstn. rewrite Zlength_correct in *. lia.
        + rewrite length_firstn. rewrite Zlength_correct in *. lia.
      - rewrite Zlength_correct in *. lia.
    }
    rewrite Hfirstn.
    assert (Happ_single :
      forall xs x,
        count_prime_hex_list (xs ++ x :: nil) =
        count_prime_hex_list xs + (if is_prime_hex x then 1 else 0)).
    {
      induction xs; intros; simpl.
      - lia.
      - rewrite IHxs. destruct (is_prime_hex a); lia.
    }
    rewrite Happ_single. reflexivity.
  }
  repeat apply split_pure_and_spatial_goals;
    try solve [dump_pre_spatial; subst; try assumption; try lia].
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial. subst. rewrite Hstep.
    unfold is_prime_hex. rewrite H. simpl. lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_6 : p078_hex_key_entail_wit_2_6.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  assert (Hstep :
    count_prime_hex_upto (i + 1) l =
    count_prime_hex_upto i l +
    (if is_prime_hex (Znth i l 0) then 1 else 0)).
  {
    unfold count_prime_hex_upto.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
      - rewrite firstn_app.
        rewrite firstn_all2.
        + replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat.
          * simpl. reflexivity.
          * rewrite length_firstn. rewrite Zlength_correct in *. lia.
        + rewrite length_firstn. rewrite Zlength_correct in *. lia.
      - rewrite Zlength_correct in *. lia.
    }
    rewrite Hfirstn.
    assert (Happ_single :
      forall xs x,
        count_prime_hex_list (xs ++ x :: nil) =
        count_prime_hex_list xs + (if is_prime_hex x then 1 else 0)).
    {
      induction xs; intros; simpl.
      - lia.
      - rewrite IHxs. destruct (is_prime_hex a); lia.
    }
    rewrite Happ_single. reflexivity.
  }
  repeat apply split_pure_and_spatial_goals;
    try solve [dump_pre_spatial; subst; try assumption; try lia].
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial. subst. rewrite Hstep.
    unfold is_prime_hex. rewrite H. simpl. lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_7 : p078_hex_key_entail_wit_2_7.
Proof.
  pre_process.
  repeat match goal with
  | Hx : Znth i (l ++ 0 :: nil) 0 <> _ |- _ =>
      rewrite app_Znth1 in Hx by lia
  end.
  assert (Hstep :
    count_prime_hex_upto (i + 1) l =
    count_prime_hex_upto i l +
    (if is_prime_hex (Znth i l 0) then 1 else 0)).
  {
    unfold count_prime_hex_upto.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
      - rewrite firstn_app.
        rewrite firstn_all2.
        + replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) l))%nat with 1%nat.
          * simpl. reflexivity.
          * rewrite length_firstn. rewrite Zlength_correct in *. lia.
        + rewrite length_firstn. rewrite Zlength_correct in *. lia.
      - rewrite Zlength_correct in *. lia.
    }
    rewrite Hfirstn.
    assert (Happ_single :
      forall xs x,
        count_prime_hex_list (xs ++ x :: nil) =
        count_prime_hex_list xs + (if is_prime_hex x then 1 else 0)).
    {
      induction xs; intros; simpl.
      - lia.
      - rewrite IHxs. destruct (is_prime_hex a); lia.
    }
    rewrite Happ_single. reflexivity.
  }
  repeat apply split_pure_and_spatial_goals;
    try solve [dump_pre_spatial; subst; try assumption; try lia].
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial. subst. rewrite Hstep.
    unfold is_prime_hex.
    repeat match goal with
    | |- context[Z.eqb ?x ?y] =>
        destruct (Z.eqb_spec x y); [congruence | simpl]
    end.
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_1 : p078_hex_key_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  repeat apply split_pure_and_spatial_goals;
    try solve [dump_pre_spatial; simpl; unfold count_prime_hex_upto; simpl; try assumption; try lia].
  - cancel (((&("n"))) # Int |-> len).
    cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
Qed.

Lemma proof_of_p078_hex_key_return_wit_1 : p078_hex_key_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  repeat apply split_pure_and_spatial_goals;
    try solve [dump_pre_spatial; try assumption].
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - dump_pre_spatial.
    unfold problem_78_spec.
    subst out.
    unfold count_prime_hex_upto.
    rewrite firstn_all2.
    + reflexivity.
    + rewrite Zlength_correct in H2. lia.
Qed.
