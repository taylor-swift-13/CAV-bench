Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260621_09334321205_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Import ListNotations.
Local Open Scope sac.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite (IntArray.seg_unfold retval_2 0 (0 + 1) nil 1).
    rewrite (IntArray.seg_empty retval_2 1 (0 + 1)).
    entailer!.
  - split_pures.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H0.
    + dump_pre_spatial; exact H.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      apply odd_collatz_init.
      unfold problem_123_pre in H1; lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2 : p123_get_odd_collatz_entail_wit_2.
Proof.
  pre_process.
  subst output_size.
  Exists (1 :: nil).
  entailer!.
  all: unfold problem_123_pre in H; lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_3 : p123_get_odd_collatz_entail_wit_3.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (app output_l_2 (cons n nil))).
    cancel (IntArray.undef_seg data (output_size + 1) 1024).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - assert (Hpre := H1).
    unfold problem_123_pre in Hpre.
    destruct Hpre as [_ Hsafe_all].
    assert (Hsafe := Hsafe_all n output_l_2 H9).
    destruct Hsafe as [_ [Hnext [Hlen _]]].
    split_pures.
    all: dump_pre_spatial; try exact H1; try exact H2; try exact H3; try exact H9; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + apply odd_collatz_odd; auto.
      rewrite <- Z.rem_mod_nonneg by lia.
      exact H.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_4 : p123_get_odd_collatz_entail_wit_4.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 1024).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - assert (Hmod0 : n mod 2 = 0).
    {
      assert (Hrem_mod : n % 2 = n mod 2) by (apply Z.rem_mod_nonneg; lia).
      rewrite Hrem_mod in H.
      pose proof (Z.mod_pos_bound n 2 ltac:(lia)).
      lia.
    }
    assert (Hpre := H1).
    unfold problem_123_pre in Hpre.
    destruct Hpre as [_ Hsafe_all].
    assert (Hsafe := Hsafe_all n output_l_2 H9).
    destruct Hsafe as [_ [_ [_ Heven_safe]]].
    specialize (Heven_safe Hmod0).
    rewrite zdiv_equiv by lia.
    split_pures.
    all: dump_pre_spatial; try exact H1; try exact H2; try exact H3; try exact H9; try lia.
    apply odd_collatz_even; auto.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_5_1 : p123_get_odd_collatz_entail_wit_5_1.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  assert (Hn_ne : n <> 1).
  { intro Hn1; subst n; change (1 ÷ 2) with 0 in H4; lia. }
  assert (Hpre := H).
  unfold problem_123_pre in Hpre.
  destruct Hpre as [_ Hsafe_all].
  assert (Hsafe := Hsafe_all n output_l_2 H9).
  destruct Hsafe as [_ [_ [Hlen _]]].
  specialize (Hlen Hn_ne).
  lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_5_2 : p123_get_odd_collatz_entail_wit_5_2.
Proof.
  pre_process.
  Exists (output_l_2 ++ n :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size (app output_l_2 (cons n nil))).
    cancel (IntArray.undef_seg data output_size 1024).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - assert (Hnext_ne : 3 * n + 1 <> 1) by lia.
    assert (Hpre := H).
    unfold problem_123_pre in Hpre.
    destruct Hpre as [_ Hsafe_all].
    assert (Hsafe := Hsafe_all (3 * n + 1) (output_l_2 ++ n :: nil) H10).
    destruct Hsafe as [_ [_ [Hlen _]]].
    split_pures.
    all: dump_pre_spatial; try exact H; try exact H0; try exact H1; try lia.
    replace (n * 3 + 1) with (3 * n + 1) by lia.
    exact H10.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_6 : p123_get_odd_collatz_entail_wit_6.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 1024).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures.
    all: dump_pre_spatial; try exact H; try exact H0; try exact H1; try exact H8; try lia.
    subst n; exact H8.
Qed.

Lemma proof_of_p123_get_odd_collatz_return_wit_1 : p123_get_odd_collatz_return_wit_1.
Proof.
  assert (p123_collatz_aux_extend_last :
    forall start fuel path current,
      collatz_aux start fuel = path ++ current :: nil ->
      current <> 1 ->
      collatz_aux start (S fuel) =
        path ++ current ::
          (if Z.even current then current / 2 else 3 * current + 1) :: nil).
  {
    intros start fuel.
    revert start.
    induction fuel as [| fuel IH]; intros start path current Hlast Hcur.
    - destruct path; inversion Hlast.
    - simpl in Hlast.
      destruct (Z.eqb start 1) eqn:Hstart.
      + apply Z.eqb_eq in Hstart; subst start.
        exfalso.
        destruct path as [| a path].
        * simpl in Hlast. inversion Hlast; subst. contradiction.
        * destruct path as [| b path]; simpl in Hlast; discriminate.
      + simpl.
        rewrite Hstart.
        destruct path as [| a path].
        * simpl in Hlast. inversion Hlast; subst.
          destruct fuel as [| fuel'].
          -- simpl.
             match goal with
             | |- context [if ?x =? 1 then _ else _] =>
                 destruct (Z.eqb x 1) eqn:Hnext
             end.
             ++ apply Z.eqb_eq in Hnext. rewrite Hnext. reflexivity.
             ++ reflexivity.
          -- simpl in H1.
             match type of H1 with
             | context [if ?x =? 1 then _ else _] =>
                 destruct (Z.eqb x 1); discriminate
             end.
        * simpl in Hlast.
          injection Hlast as Ha Htail.
          subst a.
          simpl.
          match type of Htail with
          | collatz_aux ?next fuel = path ++ current :: nil =>
              change (start :: collatz_aux next (S fuel) =
                      start :: path ++
                        current ::
                          (if Z.even current then current / 2 else 3 * current + 1) :: nil);
              rewrite (IH next path current Htail Hcur)
          end.
          reflexivity.
  }
  assert (p123_Zodd_true_of_mod_one :
    forall n, n mod 2 = 1 -> Z.odd n = true).
  {
    intros n Hmod.
    pose proof (Zmod_odd n) as Hodd.
    rewrite Hmod in Hodd.
    destruct (Z.odd n); congruence.
  }
  assert (p123_Zodd_false_of_mod_zero :
    forall n, n mod 2 = 0 -> Z.odd n = false).
  {
    intros n Hmod.
    pose proof (Zmod_odd n) as Hodd.
    rewrite Hmod in Hodd.
    destruct (Z.odd n); congruence.
  }
  assert (p123_Zeven_false_of_mod_one :
    forall n, n mod 2 = 1 -> Z.even n = false).
  {
    intros n Hmod.
    rewrite <- Z.negb_odd.
    rewrite (p123_Zodd_true_of_mod_one n Hmod).
    reflexivity.
  }
  assert (p123_Zeven_true_of_mod_zero :
    forall n, n mod 2 = 0 -> Z.even n = true).
  {
    intros n Hmod.
    rewrite <- Z.negb_odd.
    rewrite (p123_Zodd_false_of_mod_zero n Hmod).
    reflexivity.
  }
  assert (p123_odd_collatz_prefix_aux :
    forall original current odds,
      odd_collatz_prefix original current odds ->
      exists fuel path,
        collatz_aux original fuel = path ++ current :: nil /\
        Permutation odds (1 :: filter Z.odd path)).
  {
    intros original current odds Hprefix.
    induction Hprefix.
    - exists 1%nat, nil.
      simpl.
      destruct (Z.eqb original 1) eqn:Horig.
      + apply Z.eqb_eq in Horig. subst original. simpl. split; reflexivity.
      + simpl. split; reflexivity.
    - destruct IHHprefix as [fuel [path [Haux Hperm]]].
      exists (S fuel), (path ++ n :: nil).
      split.
      + rewrite (p123_collatz_aux_extend_last original fuel path n Haux H).
        rewrite (p123_Zeven_false_of_mod_one n H0).
        rewrite <- app_assoc.
        reflexivity.
      + rewrite filter_app.
        simpl.
        rewrite (p123_Zodd_true_of_mod_one n H0).
        simpl.
        change (Permutation (l ++ n :: nil) ((1 :: filter Z.odd path) ++ n :: nil)).
        apply Permutation_app_tail.
        exact Hperm.
    - destruct IHHprefix as [fuel [path [Haux Hperm]]].
      exists (S fuel), (path ++ n :: nil).
      split.
      + rewrite (p123_collatz_aux_extend_last original fuel path n Haux H).
        rewrite (p123_Zeven_true_of_mod_zero n H0).
        rewrite <- app_assoc.
        reflexivity.
      + rewrite filter_app.
        simpl.
        rewrite (p123_Zodd_false_of_mod_zero n H0).
        simpl.
        rewrite app_nil_r.
        exact Hperm.
  }
  assert (p123_problem_123_spec_of_prefix_sorted :
    forall n odds result,
      odd_collatz_prefix n 1 odds ->
      Permutation odds result ->
      Sorted Z.le result ->
      problem_123_spec n result).
  {
    intros n odds result Hprefix Hperm Hsorted.
    destruct (p123_odd_collatz_prefix_aux n 1 odds Hprefix)
      as [fuel [path [Haux Hodds]]].
    unfold problem_123_spec.
    exists (path ++ 1 :: nil).
    split.
    - unfold collatz_list.
      exists fuel.
      split.
      + exact Haux.
      + rewrite last_last. reflexivity.
    - split.
      + rewrite filter_app.
        simpl.
        eapply Permutation_trans.
        * apply Permutation_sym. exact Hperm.
        * eapply Permutation_trans.
          -- exact Hodds.
          -- apply Permutation_cons_append.
      + exact Hsorted.
  }
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  entailer!.
  unfold sorted_int_list_by in H7.
  simpl in H7.
  eapply p123_problem_123_spec_of_prefix_sorted; eauto.
Qed.
