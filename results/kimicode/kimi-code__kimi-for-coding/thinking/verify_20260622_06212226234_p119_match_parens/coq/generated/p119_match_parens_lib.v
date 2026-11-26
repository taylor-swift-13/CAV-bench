Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Lia.
Require Import ListLib.General.Length.
From AUXLib Require Import ListLib.
Require Import p119_match_parens.
Require Import string_bridge.

Local Open Scope Z.

Lemma paren_delta_values : forall x,
  paren_delta x = 1 \/ paren_delta x = -1 \/ paren_delta x = 0.
Proof.
  intros. unfold paren_delta.
  destruct (Z.eqb x 40) eqn:E1;
  destruct (Z.eqb x 41) eqn:E2; auto.
Qed.

Lemma paren_delta_eq : forall x,
  x = 40 -> paren_delta x = 1.
Proof. intros. subst. reflexivity. Qed.

Lemma paren_delta_eq2 : forall x,
  x = 41 -> paren_delta x = -1.
Proof. intros. subst. reflexivity. Qed.

Lemma paren_delta_neq : forall x,
  x <> 40 -> x <> 41 -> paren_delta x = 0.
Proof.
  intros. unfold paren_delta.
  apply Z.eqb_neq in H. rewrite H.
  apply Z.eqb_neq in H0. rewrite H0.
  reflexivity.
Qed.

Lemma Znth_out_of_range : forall {A:Type} (l:list A) i (d:A),
  i >= Zlength l -> Znth i l d = d.
Proof.
  intros. unfold Znth. apply nth_overflow. rewrite Zlength_correct in H. lia.
Qed.

Lemma paren_level_upto_0 : forall l,
  paren_level_upto 0 l = 0.
Proof.
  reflexivity.
Qed.

Lemma paren_level_upto_succ : forall i l,
  0 <= i ->
  paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0).
Proof.
  intros i l Hi.
  unfold paren_level_upto.
  assert (Z.to_nat (i+1) = S (Z.to_nat i)) by lia.
  rewrite H. simpl.
  destruct (Z_lt_ge_dec i (Zlength l)) as [Hlt | Hge].
  - (* i < length *)
    rewrite (Z2Nat.id i); [reflexivity | lia].
  - (* i >= length *)
    replace (Znth i l 0) with 0.
    + replace (Znth (Z.of_nat (Z.to_nat i)) l 0) with 0.
      -- unfold paren_delta. reflexivity.
      -- symmetry. apply Znth_out_of_range.
         rewrite (Z2Nat.id i); [exact Hge | lia].
    + symmetry. apply Znth_out_of_range. lia.
Qed.

Lemma Zabs_1 : Z.abs 1 = 1. Proof. reflexivity. Qed.
Lemma Zabs_m1 : Z.abs (-1) = 1. Proof. rewrite Z.abs_neq; lia. Qed.

Lemma Zabs_add1 : forall x : Z, Z.abs (x + 1) <= Z.abs x + 1.
Proof.
  intros. eapply Z.le_trans. apply Z.abs_triangle. rewrite Zabs_1. lia.
Qed.

Lemma Zabs_sub1 : forall x : Z, Z.abs (x - 1) <= Z.abs x + 1.
Proof.
  intros. replace (x - 1) with (x + (-1)) by lia.
  eapply Z.le_trans. apply Z.abs_triangle. rewrite Zabs_m1. lia.
Qed.

Lemma paren_level_upto_bound : forall i l,
  0 <= i -> Z.abs (paren_level_upto i l) <= i.
Proof.
  intros i l Hi.
  unfold paren_level_upto.
  remember (Z.to_nat i) as n eqn:En.
  assert (E: i = Z.of_nat n) by (subst; symmetry; apply Z2Nat.id; lia).
  rewrite E.
  clear i Hi En E.
  revert l. induction n as [|n' IH]; intros l.
  - simpl. lia.
  - rewrite Nat2Z.inj_succ. simpl.
    destruct (Z_lt_ge_dec (Z.of_nat n') (Zlength l)) as [Hlt | Hge].
    + pose proof (paren_delta_values (Znth (Z.of_nat n') l 0)) as Hd.
      destruct Hd as [Hd | [Hd | Hd]]; rewrite Hd;
      specialize (IH l);
      (eapply Z.le_trans; [apply Zabs_add1 | lia]) ||
      (eapply Z.le_trans; [apply Zabs_sub1 | lia]) ||
      lia.
    + replace (Znth (Z.of_nat n') l 0) with 0.
      -- unfold paren_delta. rewrite Z.add_0_r.
         specialize (IH l). lia.
      -- symmetry. apply Znth_out_of_range. lia.
Qed.

Lemma paren_level_upto_prefix : forall l1 l2 i,
  0 <= i <= Zlength l1 ->
  paren_level_upto i (l1 ++ l2) = paren_level_upto i l1.
Proof.
  intros l1 l2 i Hrange.
  refine (natlike_ind (fun j => 0 <= j <= Zlength l1 -> paren_level_upto j (l1 ++ l2) = paren_level_upto j l1) _ _ i _ Hrange); [ | | lia].
  - intros _. reflexivity.
  - intros j Hj IH Hj1.
    assert (Hj1': 0 <= j <= Zlength l1) by lia.
    rewrite <- Z.add_1_r.
    rewrite paren_level_upto_succ by lia.
    rewrite paren_level_upto_succ by lia.
    rewrite (IH Hj1') by lia.
    replace (Znth j (l1 ++ l2) 0) with (Znth j l1 0).
    + reflexivity.
    + symmetry. apply app_Znth1. lia.
Qed.

Lemma paren_level_upto_app : forall l1 l2 i,
  0 <= i <= Zlength l2 ->
  paren_level_upto (Zlength l1 + i) (l1 ++ l2) =
    paren_level_upto (Zlength l1) l1 + paren_level_upto i l2.
Proof.
  intros l1 l2 i Hrange.
  refine (natlike_ind (fun j => 0 <= j <= Zlength l2 -> paren_level_upto (Zlength l1 + j) (l1 ++ l2) =
    paren_level_upto (Zlength l1) l1 + paren_level_upto j l2) _ _ i _ Hrange); [ | | lia].
  - intros _. rewrite Z.add_0_r. apply paren_level_upto_prefix. split; [lia | apply Zlength_nonneg].
  - intros j Hj IH Hj2.
    assert (Hj2': 0 <= j <= Zlength l2) by lia.
    rewrite <- Z.add_1_r. rewrite Z.add_assoc.
    rewrite paren_level_upto_succ by lia.
    rewrite paren_level_upto_succ by lia.
    rewrite (IH Hj2') by lia.
    replace (Znth (Zlength l1 + j) (l1 ++ l2) 0) with (Znth j l2 0).
    + ring.
    + symmetry. rewrite app_Znth2 by lia.
      replace (Zlength l1 + j - Zlength l1) with j by lia.
      reflexivity.
Qed.

Lemma paren_good_prefix_flag_0 : forall l,
  paren_good_prefix_flag 0 l = 1.
Proof.
  reflexivity.
Qed.

Lemma paren_good_prefix_flag_succ : forall i l,
  0 <= i ->
  paren_good_prefix_flag (i + 1) l =
    if Z_leb 0 (paren_level_upto (i + 1) l) then
      paren_good_prefix_flag i l
    else 0.
Proof.
  intros i l Hi.
  unfold paren_good_prefix_flag.
  assert (Z.to_nat (i+1) = S (Z.to_nat i)) by lia.
  rewrite H. simpl.
  reflexivity.
Qed.

Lemma paren_good_prefix_flag_app_iff : forall l1 l2 i,
  0 <= i <= Zlength l2 ->
  paren_good_prefix_flag (Zlength l1 + i) (l1 ++ l2) = 1 <->
    paren_good_prefix_flag (Zlength l1) l1 = 1 /\
    (forall k, 0 <= k <= i -> paren_level_upto (Zlength l1 + k) (l1 ++ l2) >= 0).
Proof.
  intros l1 l2 i [Hi0 Hi2].
  unfold paren_good_prefix_flag.
  assert (Z.to_nat (Zlength l1 + i) = (Z.to_nat (Zlength l1) + Z.to_nat i)%nat) by lia.
  rewrite H. clear H.
  revert l2 i Hi0 Hi2.
  induction (Z.to_nat i) as [|m IH]; intros l2 i Hi0 Hi2.
  - simpl. split; intros H.
    + split; [auto | intros k [Hk0 Hk1]].
      assert (k = 0) by lia. subst k.
      rewrite paren_level_upto_app with (i := 0) by (rewrite Zlength_correct; lia).
      rewrite paren_level_upto_0. lia.
    + tauto.
  - simpl. split; intros H.
    + apply andb_prop_elim in H. destruct H as [H1 H2].
      apply Z.leb_le in H2.
      rewrite paren_level_upto_app with (i := Z.of_nat (S m)) in H2 by (rewrite Zlength_correct in *; lia).
      apply IH in H1; [|lia|lia].
      destruct H1 as [Hf Hforall].
      split; [auto | intros k [Hk0 Hk1]].
      destruct (Z_le_gt_dec k (Z.of_nat m)) as [Hkm | Hkm].
      * apply Hforall. lia.
      * assert (k = Z.of_nat (S m)) by lia. subst k. auto.
    + destruct H as [H1 H2].
      apply IH; [lia | lia | split; auto].
      intros k [Hk0 Hk1]. apply H2. lia.
Qed.

Lemma is_balanced_by_scan : forall l,
  is_balanced l = true <->
    paren_level_upto (Zlength l) l = 0 /\
    paren_good_prefix_flag (Zlength l) l = 1.
Proof.
  intros l.
  unfold is_balanced.
  remember 0 as c eqn:Hc.
  assert (Hc' : c = 0) by lia. clear Heqc. rename c into c.
  revert c Hc'.
  induction l as [|a l' IH]; intros c Hc.
  - simpl. unfold paren_level_upto, paren_good_prefix_flag. simpl.
    split; intros H.
    + split; [rewrite Hc; auto | auto].
    + destruct H. rewrite Hc. auto.
  - simpl.
    destruct (Z.eqb a 40) eqn:Ea40.
    + apply Z.eqb_eq in Ea40. subst a.
      specialize (IH (c+1)).
      rewrite IH.
      2:{ lia. }
      split; intros [H1 H2].
      * split.
        -- rewrite paren_level_upto_succ by (rewrite Zlength_correct; lia).
           rewrite Znth0_cons. rewrite paren_delta_eq by reflexivity.
           replace (Zlength (a :: l')) with (1 + Zlength l') by (symmetry; apply Zlength_cons).
           lia.
        -- rewrite paren_good_prefix_flag_succ by (rewrite Zlength_correct; lia).
           rewrite paren_level_upto_succ by (rewrite Zlength_correct; lia).
           rewrite Znth0_cons. rewrite paren_delta_eq by reflexivity.
           replace (Zlength (a :: l')) with (1 + Zlength l') in H2 by (symmetry; apply Zlength_cons).
           rewrite H2. lia.
      * split.
        -- rewrite paren_level_upto_succ in H1 by (rewrite Zlength_correct; lia).
           rewrite Znth0_cons in H1. rewrite paren_delta_eq in H1 by reflexivity.
           replace (Zlength (a :: l')) with (1 + Zlength l') in H1 by (symmetry; apply Zlength_cons).
           lia.
        -- rewrite paren_good_prefix_flag_succ in H2 by (rewrite Zlength_correct; lia).
           rewrite paren_level_upto_succ in H2 by (rewrite Zlength_correct; lia).
           rewrite Znth0_cons in H2. rewrite paren_delta_eq in H2 by reflexivity.
           replace (Zlength (a :: l')) with (1 + Zlength l') in H2 by (symmetry; apply Zlength_cons).
           destruct (Z_leb 0 (paren_level_upto 1 (a :: l'))) eqn:E; auto.
           exfalso. simpl in E. rewrite Znth0_cons in E. rewrite paren_delta_eq in E by reflexivity. lia.
    + destruct (Z.eqb a 41) eqn:Ea41.
      * apply Z.eqb_eq in Ea41. subst a.
        destruct (Z.eqb c 0) eqn:Ec0.
        -- rewrite Z.eqb_eq in Ec0. subst c. simpl.
           split; intros H.
           ++ inversion H.
           ++ destruct H as [H1 H2].
              rewrite paren_level_upto_succ in H1 by (rewrite Zlength_correct; lia).
              rewrite Znth0_cons in H1. rewrite paren_delta_eq2 in H1 by reflexivity.
              replace (Zlength (41 :: l')) with (1 + Zlength l') in H1 by (symmetry; apply Zlength_cons).
              lia.
        -- specialize (IH (c-1)).
           rewrite IH.
           2:{ lia. }
           split; intros [H1 H2].
           ++ split.
              ** rewrite paren_level_upto_succ by (rewrite Zlength_correct; lia).
                 rewrite Znth0_cons. rewrite paren_delta_eq2 by reflexivity.
                 replace (Zlength (a :: l')) with (1 + Zlength l') by (symmetry; apply Zlength_cons).
                 lia.
              ** rewrite paren_good_prefix_flag_succ by (rewrite Zlength_correct; lia).
                 rewrite paren_level_upto_succ by (rewrite Zlength_correct; lia).
                 rewrite Znth0_cons. rewrite paren_delta_eq2 by reflexivity.
                 replace (Zlength (a :: l')) with (1 + Zlength l') in H2 by (symmetry; apply Zlength_cons).
                 rewrite H2. lia.
           ++ split.
              ** rewrite paren_level_upto_succ in H1 by (rewrite Zlength_correct; lia).
                 rewrite Znth0_cons in H1. rewrite paren_delta_eq2 in H1 by reflexivity.
                 replace (Zlength (a :: l')) with (1 + Zlength l') in H1 by (symmetry; apply Zlength_cons).
                 lia.
              ** rewrite paren_good_prefix_flag_succ in H2 by (rewrite Zlength_correct; lia).
                 rewrite paren_level_upto_succ in H2 by (rewrite Zlength_correct; lia).
                 rewrite Znth0_cons in H2. rewrite paren_delta_eq2 in H2 by reflexivity.
                 replace (Zlength (a :: l')) with (1 + Zlength l') in H2 by (symmetry; apply Zlength_cons).
                 destruct (Z_leb 0 (paren_level_upto 1 (a :: l'))) eqn:E; auto.
                 exfalso. simpl in E. rewrite Znth0_cons in E. rewrite paren_delta_eq2 in E by reflexivity. lia.
      * (* a is neither 40 nor 41 *)
        assert (a <> 40 /\ a <> 41) by (split; intros E; [rewrite E in Ea40; discriminate | rewrite E in Ea41; discriminate]).
        simpl.
        specialize (IH c).
        rewrite IH.
        2:{ lia. }
        split; intros [H1 H2].
        ++ split.
           ** rewrite paren_level_upto_succ by (rewrite Zlength_correct; lia).
              rewrite Znth0_cons. rewrite paren_delta_neq by tauto.
              replace (Zlength (a :: l')) with (1 + Zlength l') by (symmetry; apply Zlength_cons).
              lia.
           ** rewrite paren_good_prefix_flag_succ by (rewrite Zlength_correct; lia).
              rewrite paren_level_upto_succ by (rewrite Zlength_correct; lia).
              rewrite Znth0_cons. rewrite paren_delta_neq by tauto.
              replace (Zlength (a :: l')) with (1 + Zlength l') in H2 by (symmetry; apply Zlength_cons).
              rewrite H2. lia.
        ++ split.
           ** rewrite paren_level_upto_succ in H1 by (rewrite Zlength_correct; lia).
              rewrite Znth0_cons in H1. rewrite paren_delta_neq in H1 by tauto.
              replace (Zlength (a :: l')) with (1 + Zlength l') in H1 by (symmetry; apply Zlength_cons).
              lia.
           ** rewrite paren_good_prefix_flag_succ in H2 by (rewrite Zlength_correct; lia).
              rewrite paren_level_upto_succ in H2 by (rewrite Zlength_correct; lia).
              rewrite Znth0_cons in H2. rewrite paren_delta_neq in H2 by tauto.
              replace (Zlength (a :: l')) with (1 + Zlength l') in H2 by (symmetry; apply Zlength_cons).
              destruct (Z_leb 0 (paren_level_upto 1 (a :: l'))) eqn:E; auto.
              exfalso. simpl in E. rewrite Znth0_cons in E. rewrite paren_delta_neq in E by tauto. lia.
Qed.
