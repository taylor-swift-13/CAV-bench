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
From SimpleC.EE.CAV.verify_20260710_00534523719_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Import ListNotations.
Local Open Scope sac.

Lemma proof_of_p123_get_odd_collatz_safety_wit_12 : p123_get_odd_collatz_safety_wit_12.
Proof.
  pre_process.
  pose proof H1 as Hpre.
  unfold problem_123_pre in Hpre.
  destruct Hpre as [_ Hpre].
  rewrite Z.rem_mod_nonneg in H by lia.
  assert (Hoddpref : odd_collatz_prefix n_pre ((3 * n + 1)%Z) (app output_l (cons n nil)))
    by (eapply odd_collatz_odd; [exact H9 | exact H0 | exact H]).
  pose proof (Hpre ((3 * n + 1)%Z) (app output_l (cons n nil)) Hoddpref) as Hstep.
  destruct Hstep as [_ [Hnext _]].
  cancel.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_safety_wit_13 : p123_get_odd_collatz_safety_wit_13.
Proof.
  pre_process.
  pose proof H1 as Hpre.
  unfold problem_123_pre in Hpre.
  destruct Hpre as [_ Hpre].
  rewrite Z.rem_mod_nonneg in H by lia.
  assert (Hoddpref : odd_collatz_prefix n_pre ((3 * n + 1)%Z) (app output_l (cons n nil)))
    by (eapply odd_collatz_odd; [exact H9 | exact H0 | exact H]).
  pose proof (Hpre ((3 * n + 1)%Z) (app output_l (cons n nil)) Hoddpref) as Hstep.
  destruct Hstep as [_ [Hnext _]].
  cancel.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof.
  pre_process.
  pose proof H1 as Hpre.
  unfold problem_123_pre in Hpre.
  destruct Hpre as [Hrange _].
  Exists ((1%Z) :: nil).
  sep_apply (IntArray.seg_single retval_2 0 1).
  replace (0 + 1) with 1 by lia.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. apply odd_collatz_init. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_1 : p123_get_odd_collatz_entail_wit_2_1.
Proof.
  pre_process.
  pose proof H1 as Hpre.
  unfold problem_123_pre in Hpre.
  destruct Hpre as [_ Hpre].
  rewrite Z.rem_mod_nonneg in H by lia.
  assert (Hmodrange : 0 <= n mod 2 < 2).
  { apply Z_mod_lt. lia. }
  assert (Heven : n mod 2 = 0) by lia.
  assert (Hoddpref : odd_collatz_prefix n_pre (n / 2) output_l_2)
    by (eapply odd_collatz_even; [exact H9 | exact H0 | exact Heven]).
  pose proof (Hpre (n / 2) output_l_2 Hoddpref) as Hstep.
  destruct Hstep as [Hcur [_ [_ _]]].
  assert (Hquot : (n ÷ 2) = (n / 2)) by (apply Z.quot_div_nonneg; lia).
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
    cancel.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. rewrite Hquot. lia.
    + dump_pre_spatial. rewrite Hquot. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. rewrite Hquot. exact Hoddpref.
    + dump_pre_spatial. pose proof (H10 H0). lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_2 : p123_get_odd_collatz_entail_wit_2_2.
Proof.
  pre_process.
  pose proof H1 as Hpre.
  unfold problem_123_pre in Hpre.
  destruct Hpre as [_ Hpre].
  rewrite Z.rem_mod_nonneg in H by lia.
  assert (Hoddpref : odd_collatz_prefix n_pre ((3 * n + 1)%Z) (app output_l_2 (cons n nil)))
    by (eapply odd_collatz_odd; [exact H9 | exact H0 | exact H]).
  pose proof (Hpre ((3 * n + 1)%Z) (app output_l_2 (cons n nil)) Hoddpref) as Hstep.
  destruct Hstep as [Hcur [_ [Hlen _]]].
  Exists (app output_l_2 (cons n nil)).
  replace (n * 3 + 1) with (3 * n + 1) by lia.
  split_pure_spatial.
  - cancel.
    cancel.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. pose proof (H10 H0). lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. exact Hoddpref.
    + dump_pre_spatial.
      intros Hneq.
      specialize (Hlen Hneq).
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
      rewrite <- H8 in Hlen.
      lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_return_wit_1 : p123_get_odd_collatz_return_wit_1.
Proof.
  pre_process.
  assert (Hspec : problem_123_spec n_pre sorted_l).
  {
    assert (Hcollatz_aux_nonempty :
      forall (n0 : Z) (fuel : nat),
        fuel <> O ->
        exists x xs, collatz_aux n0 fuel = x :: xs).
    {
      intros n0 [|fuel] Hfuel.
      - contradiction.
      - simpl.
        destruct (Z.eqb_spec n0 1).
        + subst. exists 1, nil. reflexivity.
        + exists n0, (collatz_aux (if Z.even n0 then n0 / 2 else 3 * n0 + 1) fuel).
          reflexivity.
    }
    assert (Hcollatz_aux_extend :
      forall (original : Z) (fuel : nat) (seq : list Z) (current : Z),
        collatz_aux original fuel = seq ++ [current] ->
        current <> 1 ->
        collatz_aux original (S fuel) =
          seq ++ [current; if Z.even current then current / 2 else 3 * current + 1]).
    {
      intros original fuel.
      revert original.
      induction fuel as [|fuel IH]; intros original seq current Heq Hneq.
      - destruct seq; simpl in Heq; discriminate.
      - destruct (Z.eqb_spec original 1) as [Hor1|Hor1].
        + subst.
          simpl in Heq.
          destruct seq as [|a seq'].
          * simpl in Heq. inversion Heq. subst. contradiction.
          * destruct seq'; inversion Heq.
        + set (next := if Z.even original then original / 2 else 3 * original + 1) in *.
          simpl in Heq.
          rewrite (proj2 (Z.eqb_neq original 1) Hor1) in Heq.
          destruct seq as [|a seq'].
          * simpl in Heq.
            destruct (collatz_aux next fuel) as [|b tl] eqn:Htail.
            -- inversion Heq. subst current.
               destruct fuel as [|fuel'].
               ++ cbn [collatz_aux]. rewrite (proj2 (Z.eqb_neq original 1) Hor1).
                  destruct
                    ((if Z.even original then original / 2 else 3 * original + 1) =? 1)%Z
                    eqn:Hnextb.
                  ** apply Z.eqb_eq in Hnextb. rewrite Hnextb. reflexivity.
                  ** reflexivity.
               ++ exfalso.
                  pose proof (Hcollatz_aux_nonempty next (S fuel') ltac:(discriminate)) as Hnonempty.
                  destruct Hnonempty as [x [xs Hx]].
                  rewrite Htail in Hx. discriminate Hx.
            -- exfalso.
               pose proof (f_equal (@List.tl Z) Heq) as Htl_eq.
               simpl in Htl_eq.
               change (collatz_aux next fuel = []) in Htl_eq.
               rewrite Htail in Htl_eq.
               discriminate Htl_eq.
          * simpl in Heq.
            injection Heq as Ha Htail.
            subst a.
            simpl. rewrite (proj2 (Z.eqb_neq original 1) Hor1).
            f_equal.
            eapply IH; eauto.
    }
    assert (Hmod2_eq1_even_false :
      forall n0 : Z, n0 mod 2 = 1 -> Z.even n0 = false).
    {
      intros n0 Hmod.
      destruct (Z.even n0) eqn:Heven; [|reflexivity].
      pose proof (Zmod_odd n0) as Hodd.
      rewrite Zodd_even_bool in Hodd.
      rewrite Heven in Hodd.
      simpl in Hodd.
      rewrite Hmod in Hodd.
      discriminate.
    }
    assert (Hmod2_eq0_even_true :
      forall n0 : Z, n0 mod 2 = 0 -> Z.even n0 = true).
    {
      intros n0 Hmod.
      destruct (Z.even n0) eqn:Heven; [reflexivity|].
      pose proof (Zmod_odd n0) as Hodd.
      rewrite Zodd_even_bool in Hodd.
      rewrite Heven in Hodd.
      simpl in Hodd.
      rewrite Hmod in Hodd.
      discriminate.
    }
    assert (Hcollatz_list_to_aux :
      forall (original current : Z) (seq : list Z),
        collatz_list_to original current seq ->
        exists fuel, collatz_aux original fuel = seq ++ [current]).
    {
      intros original current seq Hto.
      induction Hto as
          [|
          n1 seq1 Hto IH Hneq Hmod
          | n1 seq1 Hto IH Hneq Hmod].
      - exists 1%nat.
        simpl.
        destruct (Z.eqb_spec original 1); subst; reflexivity.
      - destruct IH as [fuel Hfuel].
        exists (S fuel).
        rewrite (Hcollatz_aux_extend original fuel seq1 n1 Hfuel Hneq).
        rewrite (Hmod2_eq1_even_false n1 Hmod).
        change ([n1; 3 * n1 + 1]) with ([n1] ++ [3 * n1 + 1]).
        rewrite <- app_assoc.
        reflexivity.
      - destruct IH as [fuel Hfuel].
        exists (S fuel).
        rewrite (Hcollatz_aux_extend original fuel seq1 n1 Hfuel Hneq).
        rewrite (Hmod2_eq0_even_true n1 Hmod).
        change ([n1; n1 / 2]) with ([n1] ++ [n1 / 2]).
        rewrite <- app_assoc.
        reflexivity.
    }
    assert (Hodd_collatz_prefix_perm :
      forall (original current : Z) (output : list Z),
        odd_collatz_prefix original current output ->
        exists seq,
          collatz_list_to original current seq /\
          Permutation output (filter Z.odd (seq ++ [1]))).
    {
      intros original current output Hpref.
      induction Hpref as
          [|
          n1 l1 Hpref IH Hneq Hmod
          | n1 l1 Hpref IH Hneq Hmod].
      - exists nil.
        split.
        + constructor.
        + simpl. reflexivity.
      - destruct IH as [seq [Hto Hperm]].
        exists (seq ++ [n1]).
        split.
        + econstructor; eauto.
        + eapply Permutation_trans.
          * apply Permutation_app_tail. exact Hperm.
          * rewrite !filter_app.
            simpl.
            rewrite Zodd_even_bool.
            match goal with
            | Hmod1 : n1 mod 2 = 1 |- _ =>
                rewrite (Hmod2_eq1_even_false n1 Hmod1)
            end.
            simpl.
            repeat rewrite <- app_assoc.
            apply Permutation_app_head.
            apply perm_swap.
      - destruct IH as [seq [Hto Hperm]].
        exists (seq ++ [n1]).
        split.
        + econstructor; eauto.
        + eapply Permutation_trans.
          * exact Hperm.
          * rewrite !filter_app.
            simpl.
            rewrite Zodd_even_bool.
            match goal with
            | Hmod0 : n1 mod 2 = 0 |- _ =>
                rewrite (Hmod2_eq0_even_true n1 Hmod0)
            end.
            simpl.
            rewrite app_nil_r.
            reflexivity.
    }
    assert (Hlast_app_singleton :
      forall (l : list Z) (d : Z), last (l ++ [1]) d = 1).
    {
      induction l as [|a l IH]; intros d; simpl.
      - reflexivity.
      - destruct l as [|b l].
        + reflexivity.
        + simpl. apply IH.
    }
    subst n.
    destruct (Hodd_collatz_prefix_perm n_pre 1 output_l_2 H17) as [seq [Hto Hperm_filter]].
    exists (seq ++ [1]).
    split.
    - destruct (Hcollatz_list_to_aux n_pre 1 seq Hto) as [fuel Hfuel].
      exists fuel.
      split.
      + exact Hfuel.
      + apply Hlast_app_singleton.
    - split.
      + eapply Permutation_trans.
        * apply Permutation_sym. exact H7.
        * exact Hperm_filter.
      + unfold sorted_int_list_by in H6.
        simpl in H6.
        exact H6.
  }
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; exact Hspec.
Qed.
