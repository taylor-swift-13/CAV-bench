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
From SimpleC.EE.CAV.verify_20260630_12064912910_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Local Open Scope sac.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof.
  pre_process.
  pose proof H1 as Hpre_tmp.
  unfold problem_123_pre in Hpre_tmp.
  destruct Hpre_tmp as [[Hn_pos Hn_lt] Hsafe].
  assert (Hinit : odd_collatz_prefix n_pre n_pre (1 :: nil)).
  { apply odd_collatz_init. lia. }
  pose proof (Hsafe n_pre (1 :: nil)) as Hstep.
  unfold collatz_step_safe in Hstep.
  specialize (Hstep Hinit).
  destruct Hstep as [[Hcur_pos Hcur_lt] [[Hnext_pos Hnext_lt] [Hlen Hdiv]]].
  Exists (1 :: nil).
  sep_apply (IntArray.seg_single retval_2 0 1).
  split_pure_spatial.
  - cancel (IntArray.seg retval_2 0 1 (1 :: nil)).
    cancel ((&(retval # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&(retval # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    replace (0 + 1) with 1 by lia.
    cancel (IntArray.undef_seg retval_2 1 1024).
  - repeat split_pures; dump_pre_spatial.
    all: simpl; rewrite ?Zlength_cons, ?Zlength_nil in *.
    all: try change (0 < 3 * n_pre + 1 < 2147483647).
    all: try solve [lia | eassumption | intros Hx; specialize (Hlen Hx); lia
                    | intros Hx; specialize (Hdiv Hx); lia].
    + intros _. split; [exact Hnext_pos | exact Hnext_lt].
    + intros Hmod.
      assert (Hmod' : n_pre mod 2 = 0).
      { rewrite <- Z.rem_mod_nonneg by lia. exact Hmod. }
      rewrite Z.quot_div_nonneg by lia.
      exact (Hdiv Hmod').
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_1 : p123_get_odd_collatz_entail_wit_2_1.
Proof.
  pre_process.
  Exists output_l_2.
  assert (Hrem_bound : 0 <= n % 2 < 2).
  { rewrite Z.rem_mod_nonneg by lia.
    apply Z.mod_pos_bound; lia. }
  assert (Hrem0 : n % 2 = 0).
  { match goal with
    | Hneq : n % 2 <> 1 |- _ => lia
    end. }
  assert (Hmod0 : n mod 2 = 0).
  { rewrite <- Z.rem_mod_nonneg by lia. exact Hrem0. }
  assert (Hquot : n ÷ 2 = n / 2).
  { rewrite Z.quot_div_nonneg by lia. reflexivity. }
  assert (Hprefix : odd_collatz_prefix n_pre (n / 2) output_l_2).
  { eapply odd_collatz_even; eauto. }
  assert (Hstep : 0 < n / 2 < INT_MAX /\
                  0 < 3 * (n / 2) + 1 < INT_MAX /\
                  (n / 2 <> 1 -> Zlength output_l_2 < 1024) /\
                  (n / 2 mod 2 = 0 -> 0 < n / 2 / 2 < INT_MAX)).
  { match goal with
    | Hpre : problem_123_pre n_pre |- _ =>
        pose proof Hpre as Hpre';
        unfold problem_123_pre in Hpre';
        destruct Hpre' as [_ Hsafe];
        specialize (Hsafe (n / 2) output_l_2);
        unfold collatz_step_safe in Hsafe;
        exact (Hsafe Hprefix)
    end. }
  destruct Hstep as [[Hcur_pos Hcur_lt] [[Hnext_pos Hnext_lt] [Hlen Hdiv]]].
  split_pure_spatial.
  - cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 1024).
  - repeat split_pures; dump_pre_spatial.
    all: try rewrite Hquot in *.
    all: try solve [lia | eassumption | intros Hx; specialize (Hlen Hx); lia].
    all: try solve [intros Hremdiv;
      let Hmoddiv := fresh "Hmoddiv" in
      assert (Hmoddiv : (n / 2) mod 2 = 0)
        by (rewrite <- Z.rem_mod_nonneg by lia; exact Hremdiv);
      rewrite Z.quot_div_nonneg by lia;
      exact (Hdiv Hmoddiv)].
    all: try solve [exact Hprefix].
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_2 : p123_get_odd_collatz_entail_wit_2_2.
Proof.
  pre_process.
  Exists (output_l_2 ++ (n :: nil)).
  assert (Hmod1 : n mod 2 = 1).
  { rewrite <- Z.rem_mod_nonneg by lia. exact H. }
  assert (Hprefix : odd_collatz_prefix n_pre (n * 3 + 1) (output_l_2 ++ (n :: nil))).
  { replace (n * 3 + 1) with (3 * n + 1) by lia.
    eapply odd_collatz_odd; eauto. }
  assert (Hstep : 0 < n * 3 + 1 < INT_MAX /\
                  0 < 3 * (n * 3 + 1) + 1 < INT_MAX /\
                  (n * 3 + 1 <> 1 -> Zlength (output_l_2 ++ (n :: nil)) < 1024) /\
                  ((n * 3 + 1) mod 2 = 0 -> 0 < (n * 3 + 1) / 2 < INT_MAX)).
  { match goal with
    | Hpre : problem_123_pre n_pre |- _ =>
        pose proof Hpre as Hpre';
        unfold problem_123_pre in Hpre';
        destruct Hpre' as [_ Hsafe];
        specialize (Hsafe (n * 3 + 1) (output_l_2 ++ (n :: nil)));
        unfold collatz_step_safe in Hsafe;
        exact (Hsafe Hprefix)
    end. }
  destruct Hstep as [[Hcur_pos Hcur_lt] [[Hnext_pos Hnext_lt] [Hlen Hdiv]]].
  split_pure_spatial.
  - cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ (n :: nil))).
    cancel (IntArray.undef_seg data (output_size + 1) 1024).
  - repeat split_pures; dump_pre_spatial;
      rewrite ?Zlength_app, ?Zlength_cons, ?Zlength_nil in *;
      simpl in *;
      try solve [lia | eassumption | intros Hx; specialize (Hlen Hx); lia
                 | intros Hx; specialize (Hdiv Hx); lia].
    intros Hrem_new.
    assert (Hmod_new : (n * 3 + 1) mod 2 = 0).
    { rewrite <- Z.rem_mod_nonneg by lia. exact Hrem_new. }
    rewrite Z.quot_div_nonneg by lia.
    exact (Hdiv Hmod_new).
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_3 : p123_get_odd_collatz_entail_wit_3.
Proof.
  pre_process.
  Exists output_l.
  subst n.
  split_pure_spatial.
  - cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size output_l).
    cancel (IntArray.undef_seg data output_size 1024).
  - repeat split_pures; dump_pre_spatial; try lia; eauto.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_4 : p123_get_odd_collatz_entail_wit_4.
Proof.
  pre_process.
  Exists collected_l_2 sorted_full_l sorted_l.
  match goal with
  | H : sorted_int_list_by 1 sorted_l |- _ =>
      pose proof H as Hsorted;
      unfold sorted_int_list_by in Hsorted; simpl in Hsorted
  end.
  assert (Hspec_bridge :
            odd_collatz_prefix n_pre 1 collected_l_2 ->
            Permutation collected_l_2 sorted_l ->
            problem_123_spec n_pre sorted_l).
  {
    intros Hpref Hperm.
    unfold problem_123_spec.
    assert (Hprefix_path :
              forall current output,
                odd_collatz_prefix n_pre current output ->
                exists fuel path,
                  (forall extra,
                      collatz_aux n_pre (fuel + extra)%nat =
                      path ++ collatz_aux current extra) /\
                  Permutation output (1 :: filter (fun x => Z.odd x) path)).
    {
      intros current output Hpref_any.
      induction Hpref_any.
      - exists 0%nat, (@nil Z).
        split.
        + intros extra. simpl. reflexivity.
        + simpl. apply Permutation_refl.
      - destruct IHHpref_any as [fuel [path [Hfuel Hperm_old]]].
        assert (Heven_false : Z.even n0 = false).
        { match goal with
          | Hmod : n0 mod 2 = 1 |- _ =>
              rewrite Zmod_even in Hmod;
              destruct (Z.even n0); try lia; reflexivity
          end. }
        assert (Hodd_true : Z.odd n0 = true).
        { rewrite <- Z.negb_even. rewrite Heven_false. reflexivity. }
        exists (S fuel), (path ++ n0 :: nil).
        split.
        + intros extra.
          replace (S fuel + extra)%nat with (fuel + S extra)%nat by lia.
          rewrite Hfuel.
          simpl.
          destruct (Z.eqb_spec n0 1) as [Heq | Hneq].
          * contradiction.
          * rewrite Heven_false.
            rewrite <- app_assoc.
            simpl.
            reflexivity.
        + rewrite filter_app.
          simpl.
          rewrite Hodd_true.
          simpl.
          eapply Permutation_trans.
          * apply Permutation_app_tail. exact Hperm_old.
          * simpl. apply Permutation_refl.
      - destruct IHHpref_any as [fuel [path [Hfuel Hperm_old]]].
        assert (Heven_true : Z.even n0 = true).
        { match goal with
          | Hmod : n0 mod 2 = 0 |- _ =>
              rewrite Zmod_even in Hmod;
              destruct (Z.even n0); try lia; reflexivity
          end. }
        assert (Hodd_false : Z.odd n0 = false).
        { rewrite <- Z.negb_even. rewrite Heven_true. reflexivity. }
        exists (S fuel), (path ++ n0 :: nil).
        split.
        + intros extra.
          replace (S fuel + extra)%nat with (fuel + S extra)%nat by lia.
          rewrite Hfuel.
          simpl.
          destruct (Z.eqb_spec n0 1) as [Heq | Hneq].
          * contradiction.
          * rewrite Heven_true.
            rewrite <- app_assoc.
            simpl.
            reflexivity.
        + rewrite filter_app.
          simpl.
          rewrite Hodd_false.
          simpl.
          rewrite app_nil_r.
          exact Hperm_old.
    }
    destruct (Hprefix_path 1 collected_l_2 Hpref)
      as [fuel [path [Hfuel Hperm_path]]].
    exists (path ++ 1 :: nil).
    split.
    - exists (fuel + 1)%nat.
      split.
      + rewrite Hfuel.
        simpl.
        reflexivity.
      + apply last_last.
    - split.
      + eapply Permutation_trans.
        * apply Permutation_sym. exact Hperm.
        * eapply Permutation_trans.
          -- exact Hperm_path.
          -- rewrite filter_app.
             simpl.
             apply Permutation_cons_append.
      + exact Hsorted.
  }
  split_pure_spatial.
  - cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full data 1024 sorted_full_l).
  - repeat split_pures; dump_pre_spatial; try lia; try eassumption.
    eapply Hspec_bridge; eassumption.
Qed.

Lemma proof_of_p123_get_odd_collatz_return_wit_1 : p123_get_odd_collatz_return_wit_1.
Proof.
  pre_process.
  Exists data_l_2 output_l_2 output_size_2 data_2.
  split_pure_spatial.
  - cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full data_2 1024 data_l_2).
  - repeat split_pures; dump_pre_spatial; try lia; eauto.
Qed.
