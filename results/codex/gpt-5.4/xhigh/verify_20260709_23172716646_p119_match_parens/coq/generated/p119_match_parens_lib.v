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
From SimpleC.EE.CAV.verify_20260709_23172716646_p119_match_parens Require Import p119_match_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p119_match_parens.
Local Open Scope sac.

Lemma level_cons_nat :
  forall n x xs,
    paren_level_upto_nat (S n) (x :: xs) =
    paren_delta x + paren_level_upto_nat n xs.
Proof.
  induction n as [|n IH]; intros x xs; simpl.
  - rewrite Znth0_cons. lia.
  - replace (paren_level_upto_nat n (x :: xs) + paren_delta (Znth (Z.of_nat n) (x :: xs) 0))
      with (paren_level_upto_nat (S n) (x :: xs)) by reflexivity.
    rewrite IH.
    rewrite Znth_cons by lia.
    replace (Z.pos (Pos.of_succ_nat n) - 1) with (Z.of_nat n) by lia.
    lia.
Qed.

Lemma level_cons :
  forall j x xs,
    0 <= j ->
    paren_level_upto (j + 1) (x :: xs) =
    paren_delta x + paren_level_upto j xs.
Proof.
  intros j x xs Hj.
  unfold paren_level_upto.
  replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
  apply level_cons_nat.
Qed.

Lemma flag_iff :
  forall n l,
    paren_good_prefix_bool_nat n l = true <->
    forall j, 0 <= j <= Z.of_nat n -> 0 <= paren_level_upto j l.
Proof.
  induction n as [|n IH]; intros l; simpl.
  - split.
    + intros _. intros j Hj. assert (j = 0) by lia. subst j. reflexivity.
    + intros _. reflexivity.
  - rewrite andb_true_iff.
    split.
    + intros [Hpref Hlast] j Hj.
      destruct Hj as [Hj0 Hj1].
      assert (Hcase : j <= Z.of_nat n \/ j = Z.of_nat n + 1) by lia.
      destruct Hcase as [Hle | ->].
      * pose proof (proj1 (IH l) Hpref) as Hpref'.
        exact (Hpref' j (conj Hj0 Hle)).
      * apply Z.leb_le in Hlast. exact Hlast.
    + intros Hprop.
      split.
      * apply (proj2 (IH l)).
        intros j Hj.
        apply Hprop. lia.
      * apply Z.leb_le.
        apply Hprop. lia.
Qed.

Lemma sum_app :
  forall l1 l2,
    paren_sum_list (l1 ++ l2) = paren_sum_list l1 + paren_sum_list l2.
Proof.
  induction l1 as [|x l1 IH]; intros l2; simpl.
  - lia.
  - rewrite IH. lia.
Qed.

Lemma level_total :
  forall l,
    paren_level_upto (Zlength l) l = paren_sum_list l.
Proof.
  induction l as [|x xs IH]; simpl.
  - reflexivity.
  - unfold paren_level_upto.
    rewrite Zlength_cons.
    change (Z.succ (Zlength xs)) with (Zlength xs + 1).
    assert (Hlen_nonneg : 0 <= Zlength xs).
    { rewrite Zlength_correct. lia. }
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    replace (Z.to_nat (Zlength xs) + 1)%nat with (S (Z.to_nat (Zlength xs))) by lia.
    rewrite level_cons_nat.
    rewrite <- IH.
    reflexivity.
Qed.

Lemma level_full_perm :
  forall l1 l2,
    paren_level_upto (Zlength (l1 ++ l2)) (l1 ++ l2) =
    paren_level_upto (Zlength (l2 ++ l1)) (l2 ++ l1).
Proof.
  intros l1 l2.
  rewrite !level_total.
  rewrite !sum_app.
  lia.
Qed.

Lemma check_parens_z_inner_spec :
  forall l c,
    0 <= c ->
    check_parens_z_inner l c = true <->
    c + paren_level_upto (Zlength l) l = 0 /\
    forall j, 0 <= j <= Zlength l -> 0 <= c + paren_level_upto j l.
Proof.
  induction l as [|x xs IH]; intros c Hc; simpl.
  - split.
    + intros H.
      apply Z.eqb_eq in H.
      subst c.
      split.
      * reflexivity.
      * intros j Hj.
        rewrite Zlength_nil in Hj.
        assert (j = 0) by lia.
        subst j.
        reflexivity.
    + intros [Htot _].
      apply Z.eqb_eq.
      rewrite Zlength_nil in Htot.
      unfold paren_level_upto in Htot.
      simpl in Htot.
      lia.
  - destruct (Z.eqb x 40) eqn:Hx40.
    + apply Z.eqb_eq in Hx40.
      subst x.
      specialize (IH (c + 1)).
      assert (Hc1 : 0 <= c + 1) by lia.
      assert (Hlenxs : 0 <= Zlength xs).
      { rewrite Zlength_correct. lia. }
      rewrite (IH Hc1).
      split.
      * intros [Htot Hpref].
        split.
        -- replace (Zlength (40 :: xs)) with (Zlength xs + 1)
             by (rewrite Zlength_cons; lia).
           rewrite level_cons by exact Hlenxs.
           change (paren_delta 40) with 1.
           lia.
        -- intros j Hj.
           destruct (Z.eq_dec j 0) as [-> | Hj0].
           ++ unfold paren_level_upto. simpl. lia.
           ++ assert (Hj' : 0 <= j - 1 <= Zlength xs).
              { rewrite Zlength_cons in Hj. lia. }
              specialize (Hpref (j - 1) Hj').
              replace j with ((j - 1) + 1) by lia.
              rewrite level_cons by lia.
              change (paren_delta 40) with 1.
              lia.
      * intros [Htot Hpref].
        split.
        -- replace (Zlength (40 :: xs)) with (Zlength xs + 1) in Htot
             by (rewrite Zlength_cons; lia).
           rewrite level_cons in Htot by exact Hlenxs.
           change (paren_delta 40) with 1 in Htot.
           lia.
        -- intros j Hj.
           assert (Hj' : 0 <= j + 1 <= Zlength (40 :: xs)).
           { rewrite Zlength_cons. lia. }
           specialize (Hpref (j + 1) Hj').
           rewrite level_cons in Hpref by lia.
           change (paren_delta 40) with 1 in Hpref.
           lia.
    + destruct (Z.eqb x 41) eqn:Hx41.
      * apply Z.eqb_eq in Hx41.
        subst x.
        destruct (Z.eqb c 0) eqn:Hc0.
        -- apply Z.eqb_eq in Hc0.
           subst c.
           split.
           ++ discriminate.
           ++ intros [_ Hpref].
              specialize (Hpref 1).
              assert (Hlenxs : 0 <= Zlength xs).
              { rewrite Zlength_correct. lia. }
              assert (Hj1 : 0 <= 1 <= Zlength (41 :: xs)).
              { rewrite Zlength_cons. lia. }
              specialize (Hpref Hj1).
              replace 1 with (0 + 1) in Hpref by lia.
              rewrite level_cons in Hpref by lia.
              change (paren_delta 41) with (-1) in Hpref.
              unfold paren_level_upto in Hpref.
              simpl in Hpref.
              lia.
        -- apply Z.eqb_neq in Hc0.
           assert (Hc1 : 0 <= c - 1) by lia.
           assert (Hlenxs : 0 <= Zlength xs).
           { rewrite Zlength_correct. lia. }
           specialize (IH (c - 1) Hc1).
           rewrite IH.
           split.
           ++ intros [Htot Hpref].
              split.
              ** replace (Zlength (41 :: xs)) with (Zlength xs + 1)
                   by (rewrite Zlength_cons; lia).
                 rewrite level_cons by exact Hlenxs.
                 change (paren_delta 41) with (-1).
                 lia.
              ** intros j Hj.
                 destruct (Z.eq_dec j 0) as [-> | Hj0].
                 --- unfold paren_level_upto. simpl. lia.
                 --- assert (Hj' : 0 <= j - 1 <= Zlength xs).
                     { rewrite Zlength_cons in Hj. lia. }
                     specialize (Hpref (j - 1) Hj').
                     replace j with ((j - 1) + 1) by lia.
                     rewrite level_cons by lia.
                     change (paren_delta 41) with (-1).
                     lia.
           ++ intros [Htot Hpref].
              split.
              ** replace (Zlength (41 :: xs)) with (Zlength xs + 1) in Htot
                   by (rewrite Zlength_cons; lia).
                 rewrite level_cons in Htot by exact Hlenxs.
                 change (paren_delta 41) with (-1) in Htot.
                 lia.
              ** intros j Hj.
                 assert (Hj' : 0 <= j + 1 <= Zlength (41 :: xs)).
                 { rewrite Zlength_cons. lia. }
                 specialize (Hpref (j + 1) Hj').
                 rewrite level_cons in Hpref by lia.
                 change (paren_delta 41) with (-1) in Hpref.
                 lia.
      * assert (Hx40f : Z.eqb x 40 = false) by exact Hx40.
        assert (Hx41f : Z.eqb x 41 = false) by exact Hx41.
        assert (Hlenxs : 0 <= Zlength xs).
        { rewrite Zlength_correct. lia. }
        specialize (IH c Hc).
        rewrite IH.
        split.
        -- intros [Htot Hpref].
           split.
           ++ replace (Zlength (x :: xs)) with (Zlength xs + 1)
                by (rewrite Zlength_cons; lia).
              rewrite level_cons by exact Hlenxs.
              unfold paren_delta.
              rewrite Hx40f, Hx41f.
              lia.
           ++ intros j Hj.
              destruct (Z.eq_dec j 0) as [-> | Hj0].
              ** unfold paren_level_upto. simpl. lia.
              ** assert (Hj' : 0 <= j - 1 <= Zlength xs).
                 { rewrite Zlength_cons in Hj. lia. }
                 specialize (Hpref (j - 1) Hj').
                 replace j with ((j - 1) + 1) by lia.
                 rewrite level_cons by lia.
                 unfold paren_delta.
                 rewrite Hx40f, Hx41f.
                 lia.
        -- intros [Htot Hpref].
           split.
           ++ replace (Zlength (x :: xs)) with (Zlength xs + 1) in Htot
                by (rewrite Zlength_cons; lia).
              rewrite level_cons in Htot by exact Hlenxs.
              unfold paren_delta in Htot.
              rewrite Hx40f, Hx41f in Htot.
              lia.
           ++ intros j Hj.
              assert (Hj' : 0 <= j + 1 <= Zlength (x :: xs)).
              { rewrite Zlength_cons. lia. }
              specialize (Hpref (j + 1) Hj').
              rewrite level_cons in Hpref by lia.
              unfold paren_delta in Hpref.
              rewrite Hx40f, Hx41f in Hpref.
              lia.
Qed.

Lemma is_balanced_iff_scan :
  forall l,
    is_balanced l = true <->
    paren_level_upto (Zlength l) l = 0 /\
    paren_good_prefix_flag (Zlength l) l = 1.
Proof.
  intros l.
  unfold is_balanced.
  rewrite check_parens_z_inner_spec by lia.
  split.
  - intros [Htot Hpref].
    split.
    + lia.
    + unfold paren_good_prefix_flag.
      assert (Hbool : paren_good_prefix_bool_nat (Z.to_nat (Zlength l)) l = true).
      { apply (proj2 (flag_iff (Z.to_nat (Zlength l)) l)).
        intros j Hj.
        specialize (Hpref j).
        assert (0 <= j <= Zlength l).
        { rewrite Z2Nat.id in Hj by (rewrite Zlength_correct; lia). lia. }
        specialize (Hpref H).
        lia. }
      rewrite Hbool.
      reflexivity.
  - intros [Htot Hflag].
    split.
    + lia.
    + assert (Hbool : paren_good_prefix_bool_nat (Z.to_nat (Zlength l)) l = true).
      { unfold paren_good_prefix_flag in Hflag.
        destruct (paren_good_prefix_bool_nat (Z.to_nat (Zlength l)) l); simpl in Hflag; lia. }
      pose proof (proj1 (flag_iff (Z.to_nat (Zlength l)) l) Hbool) as Hpref0.
      intros j Hj.
      specialize (Hpref0 j).
      assert (0 <= j <= Z.of_nat (Z.to_nat (Zlength l))) by lia.
      specialize (Hpref0 H).
      lia.
Qed.
