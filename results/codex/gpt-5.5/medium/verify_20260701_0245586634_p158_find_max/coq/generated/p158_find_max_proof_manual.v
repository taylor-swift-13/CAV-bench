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
Require Import Logic.SeparationLogic.ProofTheory.DerivedRules.
Require Import Logic.SeparationLogic.ProofTheory.SeparationLogic.
From SimpleC.EE.CAV.verify_20260701_0245586634_p158_find_max Require Import p158_find_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p158_find_max.
Local Open Scope sac.

Lemma proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - subst k.
    change (zeros 0) with (@nil Z).
    rewrite (IntArray.seg_empty (&( "seen_arr")) 0 0).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&( "seen_arr")) 128).
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. reflexivity.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    subst k.
    unfold reset_prefix_state_158.
    repeat split; try lia.
Qed.

Lemma proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Proof.
  pre_process.
  assert (Hzapp : zeros k ++ 0 :: nil = zeros (k + 1)).
  {
    unfold zeros.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    rewrite repeat_app.
    reflexivity.
  }
  split_pure_spatial.
  - rewrite Hzapp.
    cancel (IntArray.seg &( "seen_arr") 0 (k + 1) (zeros (k + 1))).
    cancel (IntArray.undef_seg &( "seen_arr") (k + 1) 128).
    cancel (CharPtrArray2.full words_pre words_size_pre rows).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    unfold reset_prefix_state_158 in *.
    destruct PreH17 as [Hk [Hlen Hzero]].
    repeat split; try lia.
    intros c Hc.
    destruct (Z.eq_dec c k) as [-> | Hneq].
    + unfold zeros, Znth.
      rewrite nth_repeat.
      reflexivity.
    + apply Hzero; lia.
Qed.

Lemma proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Proof.
  pre_process.
  Exists (zeros 128).
  assert (Hk128 : k = 128) by lia.
  subst k.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full (&( "seen_arr")) 0 128 (zeros 128)).
    replace (&( "seen_arr") + 0 * sizeof ( INT )) with (&( "seen_arr")) by lia.
    rewrite Z.sub_0_r.
    cancel (IntArray.full &( "seen_arr") 128 (zeros 128)).
    cancel (CharPtrArray2.full words_pre words_size_pre rows).
  - assert (Hrows_pos : 0 < Zlength rows).
    {
      unfold problem_158_pre_z, problem_158_pre, rows_to_strings_z_158 in PreH16.
      destruct rows as [| row rows_tail].
      - simpl in PreH16. contradiction.
      - rewrite Zlength_cons.
        pose proof (Zlength_nonneg rows_tail).
        lia.
    }
    unfold rows_well_formed_158 in PreH15.
    destruct PreH15 as [Hrows_len Hrows_wf].
    split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    + unfold rows_well_formed_158.
      split; assumption.
    + unfold best_prefix_state_158.
      split.
      * split; [lia | rewrite Hrows_len; lia].
      * left.
        repeat split; lia.
Qed.

Lemma proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Proof.
  pre_process.
  - Exists seen_l_2.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
      unfold reset_prefix_state_158.
      unfold reset_prefix_state_158 in PreH22.
      destruct PreH22 as [_ [Hlen _]].
      repeat split; try lia; try exact Hlen.
Qed.

Lemma proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Proof.
  pre_process.
  Exists (replace_Znth k 0 seen_l_2).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    unfold reset_prefix_state_158 in *.
    destruct PreH17 as [Hk [Hlen Hzero]].
    repeat split; try lia.
    + rewrite Zlength_replace_Znth.
      exact Hlen.
    + intros c Hc.
      destruct (Z.eq_dec c k) as [-> | Hneq].
      * rewrite Znth_replace_Znth_Same by lia.
        reflexivity.
      * rewrite Znth_replace_Znth_Diff by lia.
        apply Hzero; lia.
Qed.

Lemma proof_of_find_max_entail_wit_7 : find_max_entail_wit_7.
Proof.
  pre_process.
  assert (Hk128 : k = 128) by lia.
  subst k.
  unfold rows_well_formed_158 in PreH14.
  destruct PreH14 as [Hrows_len Hrows_wf].
  pose proof (Hrows_wf i ltac:(lia)) as Hrow_wf.
  destruct Hrow_wf as [Hrow [Hvalid [Hstrlen Hchars]]].
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    words_pre i words_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    Exists seen_l_2.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil)).
    replace (Zlength (Znth i rows nil))
      with (string_length (row_payload_z_158 (Znth i rows nil)) + 1).
    + unfold store_string.
      rewrite <- Hrow.
      split_pure_spatial.
      * cancel (IntArray.full &( "seen_arr") 128 seen_l_2).
        cancel (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows).
        cancel ((words_pre + i * 4) # Ptr |-> row_ptr).
        cancel (CharArray.full row_ptr
          (string_length (row_payload_z_158 (Znth i rows nil)) + 1)
          (Znth i rows nil)).
      * split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
        unfold rows_well_formed_158.
        split; assumption.
    + pose proof (f_equal (@Zlength Z) Hrow) as Hlen_row.
      rewrite Hlen_row.
      unfold string_length, c_string.
      repeat rewrite Zlength_correct.
      rewrite length_app.
      simpl.
      lia.
Qed.

Lemma proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Proof.
  pre_process.
  Exists seen_l_2.
  split_pure_spatial.
  - cancel (IntArray.full &( "seen_arr") 128 seen_l_2).
    cancel (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows).
    cancel ((words_pre + i * sizeof ( PTR )) # Ptr |-> row_ptr).
    cancel (store_string row_ptr (row_payload_z_158 (Znth i rows nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    + subst retval.
      unfold string_length.
      pose proof (Zlength_nonneg (row_payload_z_158 (Znth i rows nil))).
      lia.
    + unfold count_scan_state_158.
      unfold reset_prefix_state_158 in PreH15.
      destruct PreH15 as [Hreset_bounds [Hseen_len Hseen_zero]].
      unfold string_length.
      pose proof (Zlength_nonneg (row_payload_z_158 (Znth i rows nil))).
      split; [lia |].
      split; [exact Hseen_len |].
      split.
      * intros c Hc.
        left.
        split.
        -- apply Hseen_zero; lia.
        -- unfold byte_seen_158.
           intros [_ [p [Hp _]]].
           lia.
      * simpl.
        reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_9 : find_max_entail_wit_9.
Proof.
  pre_process.
  Exists seen_l_2.
  unfold rows_well_formed_158 in PreH16.
  destruct PreH16 as [Hrows_len Hrows_wf].
  pose proof (Hrows_wf i ltac:(lia)) as Hrow_wf.
  destruct Hrow_wf as [Hrow [Hvalid [Hstrlen Hchars]]].
  pose proof (c_string_char_bound
    (row_payload_z_158 (Znth i rows nil)) j Hvalid ltac:(subst len; lia))
    as Hchar_bound.
  split_pure_spatial.
  - cancel (IntArray.full &( "seen_arr") 128 seen_l_2).
    cancel (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows).
    cancel ((words_pre + i * sizeof ( PTR )) # Ptr |-> row_ptr).
    cancel (store_string row_ptr (row_payload_z_158 (Znth i rows nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    + rewrite c_string_Znth_inside by (subst len; lia).
      reflexivity.
    + unfold rows_well_formed_158.
      split; assumption.
Qed.

Lemma proof_of_find_max_entail_wit_10_1 : find_max_entail_wit_10_1.
Proof.
  pre_process.
  set (row := Znth i rows nil).
  set (payload := row_payload_z_158 row).
  set (prefix := firstn (Z.to_nat j) payload).
  assert (Hrow_wf : row = c_string payload /\
                    valid_string payload /\
                    string_length payload < INT_MAX /\
                    (forall j0,
                       0 <= j0 <= string_length payload ->
                       Z.of_nat
                         (count_unique_chars
                            (string_of_list_z_158
                               (firstn (Z.to_nat j0) payload))) <= 128) /\
                    row_unique_count_z_158 row <= 128).
  {
    unfold rows_well_formed_158 in PreH20.
    destruct PreH20 as [_ Hrows_wf].
    subst row payload.
    apply Hrows_wf; lia.
  }
  destruct Hrow_wf as [_ [Hvalid [_ [Hcount_bound _]]]].
  destruct PreH23 as [Hj_bounds [Hseen_len [Hseen_cases Hunique_old]]].
  assert (Hascii_inj_128 : forall x y,
    0 <= x < 128 ->
    0 <= y < 128 ->
    ascii_of_z_158 x = ascii_of_z_158 y ->
    x = y).
  {
    intros x y Hx Hy Heq.
    unfold ascii_of_z_158 in Heq.
    apply (f_equal nat_of_ascii) in Heq.
    repeat rewrite nat_ascii_embedding in Heq by lia.
    lia.
  }
  assert (Hcontains_append_other : forall s a c,
    Ascii.eqb c a = false ->
    string_contains c (String.append s (String a EmptyString)) =
    string_contains c s).
  {
    induction s as [| c0 s IH]; intros a c Hneq; simpl in *.
    - now rewrite Hneq.
    - destruct (Ascii.eqb c c0); auto.
  }
  assert (Hcount_append_fresh : forall s a,
    string_contains a s = false ->
    count_unique_chars (String.append s (String a EmptyString)) =
    S (count_unique_chars s)).
  {
    induction s as [| c s IH]; intros a Hfresh; simpl in *.
    - reflexivity.
    - destruct (Ascii.eqb a c) eqn:Hac; [discriminate |].
      assert (Hca : Ascii.eqb c a = false).
      {
        destruct (Ascii.eqb c a) eqn:Hca; auto.
        apply Ascii.eqb_eq in Hca.
        subst c.
        rewrite Ascii.eqb_refl in Hac.
        discriminate.
      }
      rewrite (Hcontains_append_other s a c Hca).
      rewrite (IH a Hfresh).
      destruct (string_contains c s); reflexivity.
  }
  assert (Hstring_app_single : forall l z,
    string_of_list_z_158 (l ++ z :: nil) =
    String.append (string_of_list_z_158 l)
      (String (ascii_of_z_158 z) EmptyString)).
  {
    induction l as [| a l IH]; intros z; simpl; auto.
    rewrite IH.
    reflexivity.
  }
  assert (Hfirstn_step :
    firstn (Z.to_nat (j + 1)) payload = prefix ++ ch :: nil).
  {
    subst prefix.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    rewrite Nat.add_1_r.
    assert (Hfirstn_succ : forall (l : list Z) n d,
      (n < length l)%nat ->
      firstn (S n) l = firstn n l ++ nth n l d :: nil).
    {
      induction l as [| a l IH]; intros n d Hlt; destruct n; simpl in *;
        try lia; auto.
      rewrite (IH n d) by lia.
      reflexivity.
    }
    rewrite (Hfirstn_succ payload (Z.to_nat j) 0).
    - unfold Znth in PreH17.
      f_equal.
      symmetry.
      f_equal.
      subst payload row.
      exact PreH17.
    - subst payload row len.
      unfold string_length in *.
      rewrite Zlength_correct in PreH16.
      lia.
  }
  assert (Hprefix_len : Zlength prefix = j).
  {
    subst prefix.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - subst payload row len.
      unfold string_length in *.
      rewrite Zlength_correct in PreH16.
      lia.
  }
  assert (Hprefix_Znth : forall p,
    0 <= p < j ->
    Znth p prefix 0 = Znth p payload 0).
  {
    intros p Hp.
    subst prefix.
    unfold Znth.
    rewrite nth_firstn by lia.
    reflexivity.
  }
  assert (Hprefix_bound : forall p,
    0 <= p < Zlength prefix ->
    0 <= Znth p prefix 0 < 128).
  {
    intros p Hp.
    rewrite Hprefix_Znth by lia.
    unfold valid_string, all_ascii in Hvalid.
    destruct Hvalid as [Hascii _].
    assert (Hp_payload : 0 <= p < Zlength payload).
    {
      rewrite Hprefix_len in Hp.
      subst payload row len.
      unfold string_length in *.
      lia.
    }
    pose proof (Hascii p Hp_payload).
    lia.
  }
  assert (Hnot_seen_ch : ~ byte_seen_158 row j ch).
  {
    specialize (Hseen_cases ch ltac:(lia)).
    destruct Hseen_cases as [[Hz Hnot] | [Hz Hseen]].
    - exact Hnot.
    - rewrite PreH1 in Hz.
      discriminate.
  }
  assert (Hprefix_not_ch : forall p,
    0 <= p < Zlength prefix ->
    Znth p prefix 0 <> ch).
  {
    intros p Hp Heq.
    apply Hnot_seen_ch.
    unfold byte_seen_158.
    split; [lia |].
    exists p.
    split; [lia |].
    rewrite <- Hprefix_Znth by lia.
    exact Heq.
  }
  assert (Hcontains_false : forall l z,
    0 <= z < 128 ->
    (forall p, 0 <= p < Zlength l -> 0 <= Znth p l 0 < 128) ->
    (forall p, 0 <= p < Zlength l -> Znth p l 0 <> z) ->
    string_contains (ascii_of_z_158 z) (string_of_list_z_158 l) = false).
  {
    induction l as [| a l IH]; intros z Hz Hbound Hneq; simpl.
    - reflexivity.
    - assert (Ha_bound : 0 <= a < 128).
      {
        specialize (Hbound 0).
        rewrite Znth0_cons in Hbound.
        apply Hbound.
        rewrite Zlength_cons.
        pose proof (Zlength_nonneg l).
        lia.
      }
      assert (Ha_neq : a <> z).
      {
        specialize (Hneq 0).
        rewrite Znth0_cons in Hneq.
        apply Hneq.
        rewrite Zlength_cons.
        pose proof (Zlength_nonneg l).
        lia.
      }
      destruct (Ascii.eqb (ascii_of_z_158 z) (ascii_of_z_158 a)) eqn:Heq.
      + apply Ascii.eqb_eq in Heq.
        apply Hascii_inj_128 in Heq; lia.
      + apply IH.
        * exact Hz.
        * intros p Hp.
          specialize (Hbound (p + 1)).
          rewrite Znth_cons in Hbound by lia.
          replace (p + 1 - 1) with p in Hbound by lia.
          apply Hbound.
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg l).
          lia.
        * intros p Hp.
          specialize (Hneq (p + 1)).
          rewrite Znth_cons in Hneq by lia.
          replace (p + 1 - 1) with p in Hneq by lia.
          apply Hneq.
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg l).
          lia.
  }
  assert (Hfresh :
    string_contains (ascii_of_z_158 ch) (string_of_list_z_158 prefix) = false).
  {
    apply Hcontains_false; auto; lia.
  }
  assert (Hscan_next :
    count_scan_state_158 row (j + 1)
      (replace_Znth ch 1 seen_l_2) (unique_v + 1)).
  {
    unfold count_scan_state_158.
    repeat split.
    - lia.
    - assert (Hlen_payload : len = string_length payload).
      {
        subst payload row.
        exact PreH3.
      }
      change (j + 1 <= string_length payload).
      unfold string_length in *.
      lia.
    - rewrite Zlength_replace_Znth.
      exact Hseen_len.
    - intros c Hc.
      destruct (Z.eq_dec c ch) as [-> | Hneq_c].
      + right.
        split.
        * rewrite Znth_replace_Znth_Same by lia.
          reflexivity.
        * unfold byte_seen_158.
          split; [lia |].
          exists j.
          split; [lia |].
          symmetry.
          subst row payload.
          exact PreH17.
      + rewrite Znth_replace_Znth_Diff by lia.
        specialize (Hseen_cases c Hc).
        destruct Hseen_cases as [[Hz Hnot] | [Hz Hseen]].
        * left.
          split; [exact Hz |].
          intros Hnew.
          unfold byte_seen_158 in Hnew.
          destruct Hnew as [_ [p [Hp Hpayload]]].
          destruct (Z.eq_dec p j) as [-> | Hpneq].
          -- subst row payload.
             rewrite <- PreH17 in Hpayload.
             lia.
          -- apply Hnot.
             unfold byte_seen_158.
             split; [lia |].
             exists p.
             split; [lia | exact Hpayload].
        * right.
          split; [exact Hz |].
          unfold byte_seen_158 in *.
          destruct Hseen as [Hcrange [p [Hp Hpayload]]].
          split; [exact Hcrange |].
          exists p.
          split; [lia | exact Hpayload].
    - change (unique_v + 1 =
        Z.of_nat
          (count_unique_chars
             (string_of_list_z_158
                (firstn (Z.to_nat (j + 1)) payload)))).
      rewrite Hunique_old.
      rewrite Hfirstn_step.
      rewrite Hstring_app_single.
      rewrite Hcount_append_fresh by exact Hfresh.
      rewrite Nat2Z.inj_succ.
      reflexivity.
  }
  assert (Hunique_bound_next : unique_v + 1 <= 128).
  {
    unfold count_scan_state_158 in Hscan_next.
    destruct Hscan_next as [_ [_ [_ Hunique_next]]].
    rewrite Hunique_next.
    change (Z.of_nat
      (count_unique_chars
        (string_of_list_z_158
          (firstn (Z.to_nat (j + 1)) payload))) <= 128).
    apply Hcount_bound.
    assert (Hlen_payload : len = string_length payload).
    {
      subst payload row.
      exact PreH3.
    }
    unfold string_length in *.
    lia.
  }
  Exists (replace_Znth ch 1 seen_l_2).
  unfold store_string.
  split_pure_spatial.
  - cancel (IntArray.full &( "seen_arr") 128 (replace_Znth ch 1 seen_l_2)).
    cancel (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows).
    cancel ((words_pre + i * sizeof ( PTR )) # Ptr |-> row_ptr).
    cancel (CharArray.full row_ptr (string_length (row_payload_z_158 (Znth i rows nil)) + 1)
      (c_string (row_payload_z_158 (Znth i rows nil)))).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_10_2 : find_max_entail_wit_10_2.
Proof.
  pre_process.
  set (row := Znth i rows nil).
  set (payload := row_payload_z_158 row).
  set (prefix := firstn (Z.to_nat j) payload).
  assert (Hrow_wf : row = c_string payload /\
                    valid_string payload /\
                    string_length payload < INT_MAX /\
                    (forall j0,
                       0 <= j0 <= string_length payload ->
                       Z.of_nat
                         (count_unique_chars
                            (string_of_list_z_158
                               (firstn (Z.to_nat j0) payload))) <= 128) /\
                    row_unique_count_z_158 row <= 128).
  {
    unfold rows_well_formed_158 in PreH20.
    destruct PreH20 as [_ Hrows_wf].
    subst row payload.
    apply Hrows_wf; lia.
  }
  destruct Hrow_wf as [_ [Hvalid [_ [_ _]]]].
  destruct PreH23 as [Hj_bounds [Hseen_len [Hseen_cases Hunique_old]]].
  assert (Hcontains_append_other : forall s a c,
    Ascii.eqb c a = false ->
    string_contains c (String.append s (String a EmptyString)) =
    string_contains c s).
  {
    induction s as [| c0 s IH]; intros a c Hneq; simpl in *.
    - now rewrite Hneq.
    - destruct (Ascii.eqb c c0); auto.
  }
  assert (Hcontains_append_same : forall s a,
    string_contains a (String.append s (String a EmptyString)) = true).
  {
    induction s as [| c s IH]; intros a; simpl.
    - rewrite Ascii.eqb_refl.
      reflexivity.
    - destruct (Ascii.eqb a c); auto.
  }
  assert (Hcount_append_fresh : forall s a,
    string_contains a s = false ->
    count_unique_chars (String.append s (String a EmptyString)) =
    S (count_unique_chars s)).
  {
    induction s as [| c s IH]; intros a Hfresh; simpl in *.
    - reflexivity.
    - destruct (Ascii.eqb a c) eqn:Hac; [discriminate |].
      assert (Hca : Ascii.eqb c a = false).
      {
        destruct (Ascii.eqb c a) eqn:Hca; auto.
        apply Ascii.eqb_eq in Hca.
        subst c.
        rewrite Ascii.eqb_refl in Hac.
        discriminate.
      }
      rewrite (Hcontains_append_other s a c Hca).
      rewrite (IH a Hfresh).
      destruct (string_contains c s); reflexivity.
  }
  assert (Hcount_append_seen : forall s a,
    string_contains a s = true ->
    count_unique_chars (String.append s (String a EmptyString)) =
    count_unique_chars s).
  {
    induction s as [| c s IH]; intros a Hseen; simpl in *.
    - discriminate.
    - destruct (Ascii.eqb a c) eqn:Hac.
      + apply Ascii.eqb_eq in Hac.
        subst c.
        rewrite Hcontains_append_same.
        destruct (string_contains a s) eqn:Hs.
        * apply IH.
          exact Hs.
        * rewrite Hcount_append_fresh by exact Hs.
          reflexivity.
      + simpl.
        assert (Hca : Ascii.eqb c a = false).
        {
          destruct (Ascii.eqb c a) eqn:Hca; auto.
          apply Ascii.eqb_eq in Hca.
          subst c.
          rewrite Ascii.eqb_refl in Hac.
          discriminate.
        }
        rewrite (Hcontains_append_other s a c Hca).
        rewrite (IH a Hseen).
        destruct (string_contains c s); reflexivity.
  }
  assert (Hstring_app_single : forall l z,
    string_of_list_z_158 (l ++ z :: nil) =
    String.append (string_of_list_z_158 l)
      (String (ascii_of_z_158 z) EmptyString)).
  {
    induction l as [| a l IH]; intros z; simpl; auto.
    rewrite IH.
    reflexivity.
  }
  assert (Hfirstn_step :
    firstn (Z.to_nat (j + 1)) payload = prefix ++ ch :: nil).
  {
    subst prefix.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    rewrite Nat.add_1_r.
    assert (Hfirstn_succ : forall (l : list Z) n d,
      (n < length l)%nat ->
      firstn (S n) l = firstn n l ++ nth n l d :: nil).
    {
      induction l as [| a l IH]; intros n d Hlt; destruct n; simpl in *;
        try lia; auto.
      rewrite (IH n d) by lia.
      reflexivity.
    }
    rewrite (Hfirstn_succ payload (Z.to_nat j) 0).
    - unfold Znth in PreH17.
      f_equal.
      symmetry.
      f_equal.
      subst payload row.
      exact PreH17.
    - subst payload row len.
      unfold string_length in *.
      rewrite Zlength_correct in PreH16.
      lia.
  }
  assert (Hprefix_len : Zlength prefix = j).
  {
    subst prefix.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - subst payload row len.
      unfold string_length in *.
      rewrite Zlength_correct in PreH16.
      lia.
  }
  assert (Hprefix_Znth : forall p,
    0 <= p < j ->
    Znth p prefix 0 = Znth p payload 0).
  {
    intros p Hp.
    subst prefix.
    unfold Znth.
    rewrite nth_firstn by lia.
    reflexivity.
  }
  assert (Hprefix_bound : forall p,
    0 <= p < Zlength prefix ->
    0 <= Znth p prefix 0 < 128).
  {
    intros p Hp.
    rewrite Hprefix_Znth by lia.
    unfold valid_string, all_ascii in Hvalid.
    destruct Hvalid as [Hascii _].
    assert (Hp_payload : 0 <= p < Zlength payload).
    {
      rewrite Hprefix_len in Hp.
      subst payload row len.
      unfold string_length in *.
      lia.
    }
    pose proof (Hascii p Hp_payload).
    lia.
  }
  assert (Hseen_ch : byte_seen_158 row j ch).
  {
    specialize (Hseen_cases ch ltac:(lia)).
    destruct Hseen_cases as [[Hz _] | [_ Hseen]].
    - exfalso.
      apply PreH1.
      exact Hz.
    - exact Hseen.
  }
  assert (Hcontains_true : forall l z p,
    0 <= z < 128 ->
    0 <= p < Zlength l ->
    (forall q, 0 <= q < Zlength l -> 0 <= Znth q l 0 < 128) ->
    Znth p l 0 = z ->
    string_contains (ascii_of_z_158 z) (string_of_list_z_158 l) = true).
  {
    induction l as [| a l IH]; intros z p Hz Hp Hbound Hnth; simpl in *.
    - rewrite Zlength_nil in Hp.
      lia.
    - destruct (Z.eq_dec p 0) as [-> | Hp0].
      + rewrite Znth0_cons in Hnth.
        subst a.
        rewrite Ascii.eqb_refl.
        reflexivity.
      + rewrite Znth_cons in Hnth by lia.
        destruct (Ascii.eqb (ascii_of_z_158 z) (ascii_of_z_158 a)) eqn:Heq; auto.
        apply IH with (p := p - 1).
        * exact Hz.
        * rewrite Zlength_cons in Hp.
          pose proof (Zlength_nonneg l).
          lia.
        * intros q Hq.
          specialize (Hbound (q + 1)).
          rewrite Znth_cons in Hbound by lia.
          replace (q + 1 - 1) with q in Hbound by lia.
          apply Hbound.
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg l).
          lia.
        * exact Hnth.
  }
  assert (Hseen_prefix :
    string_contains (ascii_of_z_158 ch) (string_of_list_z_158 prefix) = true).
  {
    unfold byte_seen_158 in Hseen_ch.
    destruct Hseen_ch as [_ [p [Hp Hpayload]]].
    apply Hcontains_true with (p := p).
    - lia.
    - rewrite Hprefix_len.
      lia.
    - exact Hprefix_bound.
    - rewrite Hprefix_Znth by lia.
      exact Hpayload.
  }
  assert (Hscan_next :
    count_scan_state_158 row (j + 1) seen_l_2 unique_v).
  {
    unfold count_scan_state_158.
    repeat split.
    - lia.
    - assert (Hlen_payload : len = string_length payload).
      {
        subst payload row.
        exact PreH3.
      }
      change (j + 1 <= string_length payload).
      unfold string_length in *.
      lia.
    - exact Hseen_len.
    - intros c Hc.
      specialize (Hseen_cases c Hc).
      destruct Hseen_cases as [[Hz Hnot] | [Hz Hseen]].
      + left.
        split; [exact Hz |].
        intros Hnew.
        unfold byte_seen_158 in Hnew.
        destruct Hnew as [_ [p [Hp Hpayload]]].
        destruct (Z.eq_dec p j) as [-> | Hpneq].
        * subst row payload.
          rewrite <- PreH17 in Hpayload.
          subst c.
          rewrite Hz in PreH1.
          contradiction.
        * apply Hnot.
          unfold byte_seen_158.
          split; [lia |].
          exists p.
          split; [lia | exact Hpayload].
      + right.
        split; [exact Hz |].
        unfold byte_seen_158 in *.
        destruct Hseen as [Hcrange [p [Hp Hpayload]]].
        split; [exact Hcrange |].
        exists p.
        split; [lia | exact Hpayload].
    - change (unique_v =
        Z.of_nat
          (count_unique_chars
             (string_of_list_z_158
                (firstn (Z.to_nat (j + 1)) payload)))).
      rewrite Hunique_old.
      rewrite Hfirstn_step.
      rewrite Hstring_app_single.
      rewrite Hcount_append_seen by exact Hseen_prefix.
      reflexivity.
  }
  Exists seen_l_2.
  unfold store_string.
  split_pure_spatial.
  - cancel (IntArray.full &( "seen_arr") 128 seen_l_2).
    cancel (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows).
    cancel ((words_pre + i * sizeof ( PTR )) # Ptr |-> row_ptr).
    cancel (CharArray.full row_ptr (string_length (row_payload_z_158 (Znth i rows nil)) + 1)
      (c_string (row_payload_z_158 (Znth i rows nil)))).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Proof.
  pre_process.
  assert (Hj_len : j = len) by lia.
  assert (Hunique_row :
    unique_v = row_unique_count_z_158 (Znth i rows nil)).
  {
    unfold count_scan_state_158 in PreH19.
    destruct PreH19 as [_ [_ [_ Hunique]]].
    rewrite Hunique.
    subst j len.
    unfold row_unique_count_z_158, row_string_z_158, string_length.
    f_equal.
    f_equal.
    rewrite firstn_all2.
    - reflexivity.
    - rewrite Zlength_correct.
      lia.
  }
  Exists seen_l_2.
  entailer!.
  all: try lia; try assumption; try exact Hunique_row; try reflexivity.
  repeat eapply derivable1_sepcon_elim2.
  cancel (store_string row_ptr (row_payload_z_158 (Znth i rows nil))).
Qed.
