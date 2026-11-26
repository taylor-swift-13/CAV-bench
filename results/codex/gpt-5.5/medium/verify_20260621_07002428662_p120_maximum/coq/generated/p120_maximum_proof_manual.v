Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Sorted.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260621_07002428662_p120_maximum Require Import p120_maximum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p120_maximum.
Local Open Scope sac.

Lemma proof_of_p120_maximum_entail_wit_1 : p120_maximum_entail_wit_1.
Proof.
  pre_process.
  Exists (sublist 0 arr_size_pre input_l) (sublist 0 0 input_l).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 arr_size_pre).
  entailer!.
  rewrite (IntArray.seg_empty retval_2 0 0).
  entailer!.
Qed.

Lemma proof_of_p120_maximum_entail_wit_2 : p120_maximum_entail_wit_2.
Proof.
  pre_process.
  Exists (sublist (i + 1) arr_size_pre input_l) (sublist 0 (i + 1) input_l).
  entailer!.
  unfold copy_prefix.
  replace (sublist 0 (i + 1) input_l)
    with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  - subst tmp_l_2; reflexivity.
  - symmetry.
    rewrite sublist_split with (mid := i) by lia.
    rewrite sublist_single with (d := 0%Z) by lia.
    reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_3 : p120_maximum_entail_wit_3.
Proof.
  pre_process.
  assert (i = arr_size_pre) by lia.
  subst i.
  subst tmp_l.
  rewrite sublist_self by lia.
  entailer!.
Qed.

Lemma proof_of_p120_maximum_entail_wit_4 : p120_maximum_entail_wit_4.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2
    (sublist (arr_size_pre - k_pre) arr_size_pre sorted_l_2)
    (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + 0) sorted_l_2).
  prop_apply (IntArray.undef_full_length_range retval k_pre).
  Intros.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval k_pre).
  entailer!.
  - replace (arr_size_pre - k_pre + 0) with (arr_size_pre - k_pre) by lia.
    replace (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre) sorted_l_2)
      with (@nil Z).
    + rewrite (IntArray.seg_empty retval 0 0).
      entailer!.
    + unfold sublist.
      rewrite skipn_all2.
      * reflexivity.
      * rewrite length_firstn; lia.
  - replace (arr_size_pre - k_pre + 0) with (arr_size_pre - k_pre) by lia.
    reflexivity.
  - rewrite Zlength_sublist by lia.
    rewrite Zlength_sublist by lia.
    lia.
Qed.

Lemma proof_of_p120_maximum_entail_wit_5 : p120_maximum_entail_wit_5.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2
    (sublist (arr_size_pre - k_pre + (i + 1)) arr_size_pre sorted_l_2)
    (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + (i + 1)) sorted_l_2).
  entailer!.
  replace (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + (i + 1)) sorted_l_2)
      with (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + i) sorted_l_2 ++
            Znth (arr_size_pre - k_pre + i) sorted_full_l_2 0 :: nil).
  - rewrite <- H12.
    cancel (IntArray.seg data 0 (i + 1)
      (output_l_2 ++ Znth (arr_size_pre - k_pre + i) sorted_full_l_2 0 :: nil)).
  - symmetry.
    rewrite sublist_split with (mid := arr_size_pre - k_pre + i) by lia.
    replace (arr_size_pre - k_pre + (i + 1)) with
      (arr_size_pre - k_pre + i + 1) by lia.
    rewrite sublist_single with (d := 0%Z) by lia.
    assert (HZnth:
      Znth (arr_size_pre - k_pre + i) sorted_l_2 0 =
      Znth (arr_size_pre - k_pre + i) sorted_full_l_2 0).
    {
      rewrite <- H16.
      rewrite Znth_sublist by lia.
      replace (arr_size_pre - k_pre + i + 0) with
        (arr_size_pre - k_pre + i) by lia.
      replace (arr_size_pre - k_pre + i - 0) with
        (arr_size_pre - k_pre + i) by lia.
      reflexivity.
    }
    rewrite HZnth.
    reflexivity.
  - rewrite Zlength_sublist by lia.
    rewrite Zlength_sublist by lia.
    lia.
Qed.

Lemma proof_of_p120_maximum_return_wit_1 : p120_maximum_return_wit_1.
Proof.
  pre_process.
  assert (i = k_pre) by lia.
  subst i.
  Exists output_l_2 data_2.
  entailer!.
  - assert (In_sublist_in_local :
      forall (A : Type) (l : list A) lo hi (x : A),
        In x (sublist lo hi l) -> In x l).
    {
      intros A l lo hi x HIn.
      unfold sublist in HIn.
      assert (Hfirst: forall n (l0 : list A) x0,
                In x0 (firstn n l0) -> In x0 l0).
      {
        induction n; intros l0 x0 Hin; destruct l0; simpl in *; try contradiction.
        destruct Hin as [Hin | Hin].
        - left; exact Hin.
        - right; eapply IHn; eauto.
      }
      assert (Hskip: forall n (l0 : list A) x0,
                In x0 (skipn n l0) -> In x0 l0).
      {
        induction n; intros l0 x0 Hin; destruct l0; simpl in *; try contradiction.
        - exact Hin.
        - right; eapply IHn; eauto.
      }
      apply Hfirst with (n := Z.to_nat hi).
      apply Hskip with (n := Z.to_nat lo).
      exact HIn.
    }
    assert (sublist_Z_nil_same_local :
      forall (A : Type) (l : list A) j,
        0 <= j -> sublist j j l = nil).
    {
      intros A l j Hj.
      unfold sublist.
      rewrite skipn_all2.
      - reflexivity.
      - rewrite length_firstn; lia.
    }
    assert (StronglySorted_sublist_Z_local :
      forall (l : list Z) lo hi,
        StronglySorted Z.le l ->
        StronglySorted Z.le (sublist lo hi l)).
    {
      intros l lo hi Hs.
      revert lo hi.
      induction Hs as [| a l' Hs IH Hall]; intros lo hi.
      - unfold sublist; simpl.
        destruct (Z.to_nat hi); simpl; destruct (Z.to_nat lo); constructor.
      - destruct (Z_lt_le_dec 0 hi) as [Hhi | Hhi].
        + destruct (Z_lt_le_dec 0 lo) as [Hlo | Hlo].
          * unfold sublist.
            assert (Z.to_nat lo = S (Z.to_nat (lo - 1))) as HloS by lia.
            assert (Z.to_nat hi = S (Z.to_nat (hi - 1))) as HhiS by lia.
            rewrite HloS, HhiS.
            simpl.
            fold (@sublist Z (lo - 1) (hi - 1) l').
            apply IH.
          * unfold sublist.
            assert (Z.to_nat lo = 0%nat) as Hlo0 by lia.
            assert (Z.to_nat hi = S (Z.to_nat (hi - 1))) as HhiS by lia.
            rewrite Hlo0, HhiS.
            simpl.
            constructor.
            -- change (StronglySorted Z.le (sublist 0 (hi - 1) l')).
               apply IH.
            -- rewrite Forall_forall in *.
               intros z Hz.
               apply Hall.
               eapply In_sublist_in_local with (lo := 0) (hi := hi - 1); eauto.
        + unfold sublist.
          assert (Z.to_nat hi = 0%nat) as Hhi0 by lia.
          rewrite Hhi0.
          simpl.
          destruct (Z.to_nat lo); constructor.
    }
    assert (StronglySorted_app_cross_Z_local :
      forall l1 l2 y x,
        StronglySorted Z.le (l1 ++ l2) ->
        In y l1 ->
        In x l2 ->
        y <= x).
    {
      induction l1 as [| a l1 IH]; intros l2 y x Hs Hy Hx; simpl in Hy.
      - contradiction.
      - inversion Hs as [| ? ? Htail Hall]; subst.
        destruct Hy as [Hy | Hy].
        + subst y.
          rewrite Forall_forall in Hall.
          apply Hall.
          apply in_or_app; right; exact Hx.
        + eapply IH; eauto.
    }
    assert (sorted_sublist_Z_le_local :
      forall (l : list Z) lo hi j,
        Sorted Z.le l ->
        0 <= lo <= j ->
        j < hi <= Zlength l ->
        forall x y,
          In x (sublist j hi l) ->
          In y (sublist lo j l) ->
          y <= x).
    {
      intros l lo hi j Hs Hlo Hhi x y Hx Hy.
      apply Sorted_StronglySorted in Hs.
      2: (intros a b c Hab Hbc; lia).
      pose proof (StronglySorted_sublist_Z_local l lo hi Hs) as Hsub.
      rewrite (sublist_split lo hi j l) in Hsub by lia.
      eapply StronglySorted_app_cross_Z_local; eauto.
    }
    assert (sorted_sublist_suffix_sorted_local :
      forall (l : list Z) lo hi,
        Sorted Z.le l ->
        Sorted Z.le (sublist lo hi l)).
    {
      intros l lo hi Hs.
      apply Sorted_StronglySorted in Hs.
      2: (intros a b c Hab Hbc; lia).
      apply StronglySorted_Sorted.
      apply StronglySorted_sublist_Z_local.
      exact Hs.
    }
    rewrite H12.
    unfold problem_120_spec.
    repeat split.
    + rewrite Zlength_sublist by lia. lia.
    + apply sorted_sublist_suffix_sorted_local.
      unfold sorted_int_list_by in H17; simpl in H17; exact H17.
    + exists (sublist 0 (arr_size_pre - k_pre) sorted_l).
      split.
      * eapply Permutation_trans.
        -- apply Permutation_app_comm.
        -- replace (arr_size_pre - k_pre + k_pre) with arr_size_pre by lia.
           rewrite <- sublist_split with
             (mid := arr_size_pre - k_pre) (lo := 0) (hi := arr_size_pre)
             (l := sorted_l) by lia.
           rewrite sublist_self by lia.
           apply Permutation_sym; exact H18.
      * intros x y Hx Hy.
        destruct (Z.eq_dec k_pre 0) as [Hk0 | Hk0].
        -- subst k_pre.
           replace (Zlength output_l_2 + Zlength output_rest) with 0 in Hx by lia.
           replace (arr_size_pre - 0) with arr_size_pre in Hx by lia.
           replace (arr_size_pre - 0 + 0) with arr_size_pre in Hx by lia.
           unfold sublist in Hx.
           rewrite skipn_all2 in Hx.
           2: { rewrite length_firstn; lia. }
           contradiction.
        -- eapply sorted_sublist_Z_le_local with
             (lo := 0) (hi := arr_size_pre - k_pre + k_pre)
             (j := arr_size_pre - k_pre).
           ++ unfold sorted_int_list_by in H17; simpl in H17; exact H17.
           ++ lia.
           ++ rewrite <- H14; lia.
           ++ exact Hx.
           ++ exact Hy.
  - rewrite H12.
    rewrite Zlength_sublist by lia.
    lia.
Qed.

Lemma proof_of_p120_maximum_return_wit_2 : p120_maximum_return_wit_2.
Proof.
  pre_process.
  assert (k_pre = 0) by lia.
  subst k_pre.
  Exists (@nil Z) retval_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 0).
  entailer!.
  - rewrite (IntArray.undef_seg_empty retval_2 0).
    entailer!.
    unfold IntArray.full.
    unfold store_array.
    simpl.
    entailer!.
  - unfold problem_120_spec.
    repeat split.
    + constructor.
    + exists input_l.
      split.
      * simpl; reflexivity.
      * intros x y Hin _; contradiction.
Qed.

Lemma proof_of_p120_maximum_partial_solve_wit_6_pure : p120_maximum_partial_solve_wit_6_pure.
Proof.
  pre_process.
  prop_apply (IntArray.full_length_range arr_pre arr_size_pre input_l).
  Intros.
  entailer!.
  rewrite sizeof_int in H6.
  replace Int.max_unsigned with 4294967295 in H6 by reflexivity.
  lia.
Qed.

Lemma proof_of_p120_maximum_partial_solve_wit_10_pure : p120_maximum_partial_solve_wit_10_pure.
Proof.
  pre_process.
  prop_apply (IntArray.full_length_range tmp arr_size_pre sorted_full_l).
  Intros.
  entailer!.
  rewrite sizeof_int in H19.
  replace Int.max_unsigned with 4294967295 in H19 by reflexivity.
  lia.
Qed.
