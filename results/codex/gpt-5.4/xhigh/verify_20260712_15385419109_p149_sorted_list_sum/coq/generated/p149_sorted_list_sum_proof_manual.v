Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260712_15385419109_p149_sorted_list_sum Require Import p149_sorted_list_sum_goal.
From SimpleC.EE.CAV.verify_20260712_15385419109_p149_sorted_list_sum Require Import p149_sorted_list_sum_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p149_sorted_list_sum.
Local Open Scope sac.

Lemma proof_of_sorted_list_sum_entail_wit_1 : sorted_list_sum_entail_wit_1.
Proof.
  left.
  pre_process_default.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  rewrite (PtrArray.seg_empty retval_2 0 0).
  unfold rows_length, ptrs_length, filter_even_state_149, filter_even_prefix_149.
  simpl.
  entailer!.
  destruct PreH5 as [Hrowslen _].
  lia.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_2 : sorted_list_sum_entail_wit_2.
Proof.
  left.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    lst_pre i lst_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    Exists output_ptrs_2.
    Exists output_rows_2.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    match goal with
    | |- context [CharPtrArray2.ElemArray.full row_ptr ?n ?l] =>
        change (CharPtrArray2.ElemArray.full row_ptr n l) with
          (CharArray.full row_ptr n l)
    end.
    repeat match goal with
    | |- context [Znth i rows ?d] =>
        rewrite (Znth_indep rows i d (@nil Z)) by lia
    end.
    entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_3 : sorted_list_sum_entail_wit_3.
Proof.
  right.
  pre_process_default.
  pose proof PreH6 as Hwf_full.
  destruct PreH6 as [_ [_ Hwf]].
  specialize (Hwf i ltac:(lia)).
  destruct Hwf as [Hroweq [Hvalid Hstrlen]].
  Exists output_rows_2.
  assert (
    HZlen :
      Zlength (Znth i rows (@nil Z)) =
        string_length (row_payload_z_149 (Znth i rows (@nil Z))) + 1).
  {
    rewrite Hroweq at 1.
    unfold c_string, string_length.
    rewrite Zlength_app.
    rewrite Zlength_cons.
    rewrite Zlength_nil.
    lia.
  }
  replace
    (CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
      (Znth i rows (@nil Z)))
    with
    (CharArray.full row_ptr
      (string_length (row_payload_z_149 (Znth i rows (@nil Z))) + 1)
      (c_string (row_payload_z_149 (Znth i rows (@nil Z))))).
  2:{
    apply (f_equal2 (CharArray.full row_ptr)).
    - symmetry; exact HZlen.
    - symmetry; exact Hroweq.
  }
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_4 : sorted_list_sum_entail_wit_4.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  assert (
    HZlen :
      Zlength (Znth i rows (@nil Z)) =
        string_length (row_payload_z_149 (Znth i rows (@nil Z))) + 1).
  {
    pose proof PreH16 as Hroweq.
    rewrite Hroweq at 1.
    unfold c_string, string_length.
    rewrite Zlength_app.
    rewrite Zlength_cons.
    rewrite Zlength_nil.
    lia.
  }
  replace
    (CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
      (Znth i rows (@nil Z)))
    with
    (CharArray.full row_ptr
      (string_length (row_payload_z_149 (Znth i rows (@nil Z))) + 1)
      (c_string (row_payload_z_149 (Znth i rows (@nil Z))))).
  2:{
    apply (f_equal2 (CharArray.full row_ptr)).
    - symmetry; exact HZlen.
    - symmetry; exact PreH16.
  }
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_5_1 : sorted_list_sum_entail_wit_5_1.
Proof.
  right.
  pre_process_default.
  assert (Heven : even_row_z_149 (Znth i rows (@nil Z)) = true).
  {
    unfold even_row_z_149, row_len_z_149.
    assert (Hlen_nonneg : 0 <= len).
    {
      rewrite PreH11.
      apply string_length_nonneg.
    }
    assert (Hlen_even : Z.even len = true).
    {
      assert (Hmod_eq : len mod 2 = 0).
      {
        rewrite <- (Z.rem_mod_nonneg len 2) by lia.
        exact PreH2.
      }
      rewrite Zeven_mod.
      apply Zeq_is_eq_bool.
      exact Hmod_eq.
    }
    rewrite <- PreH11.
    exact Hlen_even.
  }
  assert (
    Hfirstn_succ :
      forall (rs : list (list Z)) (k : Z),
        0 <= k < Zlength rs ->
        firstn (Z.to_nat (k + 1)) rs =
          (firstn (Z.to_nat k) rs ++
            (cons (Znth k rs (@nil Z)) (@nil (list Z))))%list).
  {
    intros rs.
    induction rs as [|r rs IH]; intros k Hk.
    - rewrite Zlength_nil in Hk. lia.
    - rewrite Zlength_cons in Hk.
      destruct (Z.eq_dec k 0) as [-> | Hneq].
      + simpl. reflexivity.
      + assert (0 < k) by lia.
        assert (Hk' : 0 <= k - 1 < Zlength rs) by lia.
        specialize (IH (k - 1) Hk').
        replace (k - 1 + 1) with k in IH by lia.
        replace (Z.to_nat (k + 1)) with (S (Z.to_nat k))
          by (rewrite Z2Nat.inj_add by lia; simpl; lia).
        replace (Z.to_nat k) with (S (Z.to_nat (k - 1)))
          by (replace k with ((k - 1) + 1) by lia;
              rewrite Z2Nat.inj_add by lia; simpl; lia).
        simpl.
        rewrite Znth_cons by lia.
        f_equal.
        destruct rs as [|a rs']; simpl in *.
        * lia.
        * replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) in IH
            by (replace k with ((k - 1) + 1) by lia;
                rewrite Z2Nat.inj_add by lia; simpl; lia).
          simpl in IH.
          exact IH.
  }
  assert (
    Hfilter_snoc :
      forall (pref : list (list Z)) (cur : list Z),
        even_row_z_149 cur = true ->
        filter_even_rows_149 (pref ++ (cons cur (@nil (list Z)))) =
          (filter_even_rows_149 pref ++ (cons cur (@nil (list Z))))%list).
  {
    intros pref.
    induction pref as [|x xs IH]; intros cur Hcur; simpl.
    - rewrite Hcur. reflexivity.
    - destruct (even_row_z_149 x); simpl; rewrite IH by exact Hcur; reflexivity.
  }
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst_pre i lst_size_pre row_ptr rows (Znth i rows (@nil Z))) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows (@nil Z))) (Znth i rows (@nil Z))) with
    (CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
      (Znth i rows (@nil Z))) in Hmerge.
  pose proof (Hmerge ltac:(lia)) as Hlemma.
  clear Hmerge.
  assert (
    Hreorder :
      CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows **
      (((lst_pre + i * sizeof(PTR)) # Ptr |-> row_ptr) **
       CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
         (Znth i rows (@nil Z)))
      |--
      ((lst_pre + i * 4) # Ptr |-> row_ptr) **
      CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
        (Znth i rows (@nil Z)) **
      CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
  {
    rewrite sizeof_ptr.
    cancel.
  }
  assert (
    Hmerge_current :
      CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows **
      (((lst_pre + i * sizeof(PTR)) # Ptr |-> row_ptr) **
       CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
         (Znth i rows (@nil Z)))
      |--
      CharPtrArray2.full lst_pre lst_size_pre
        (replace_Znth i (Znth i rows (@nil Z)) rows)).
  {
    etransitivity.
    - exact Hreorder.
    - exact Hlemma.
  }
  Exists (app output_rows_2 (cons (Znth i rows (@nil Z)) (@nil (list Z)))).
  entailer!.
  - etransitivity.
    + exact Hmerge_current.
    + rewrite replace_Znth_Znth by lia.
      cancel.
  - destruct PreH16 as [Hrange Hstate].
    destruct PreH7 as [Hrowslen _].
    unfold filter_even_state_149, filter_even_prefix_149 in *.
    split; [lia |].
    rewrite Hstate.
    rewrite Hfirstn_succ by lia.
    rewrite Hfilter_snoc by exact Heven.
    reflexivity.
  - unfold ptrs_length in *.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - unfold rows_length in *.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_5_2 : sorted_list_sum_entail_wit_5_2.
Proof.
  right.
  pre_process_default.
  assert (Hodd : even_row_z_149 (Znth i rows (@nil Z)) = false).
  {
    unfold even_row_z_149, row_len_z_149.
    assert (Hlen_nonneg : 0 <= len).
    {
      rewrite PreH11.
      apply string_length_nonneg.
    }
    assert (Hlen_odd : Z.even len = false).
    {
      assert (Hmod_ne : len mod 2 <> 0).
      {
        intro Hmod_eq.
        apply PreH2.
        rewrite (Z.rem_mod_nonneg len 2) by lia.
        exact Hmod_eq.
      }
      rewrite Zeven_mod.
      destruct (Zeq_bool (len mod 2) 0) eqn:Hzeq.
      - exfalso. apply Hmod_ne. apply Zeq_bool_eq. exact Hzeq.
      - reflexivity.
    }
    rewrite <- PreH11.
    exact Hlen_odd.
  }
  assert (
    Hfirstn_succ :
      forall (rs : list (list Z)) (k : Z),
        0 <= k < Zlength rs ->
        firstn (Z.to_nat (k + 1)) rs =
          (firstn (Z.to_nat k) rs ++
            (cons (Znth k rs (@nil Z)) (@nil (list Z))))%list).
  {
    intros rs.
    induction rs as [|r rs IH]; intros k Hk.
    - rewrite Zlength_nil in Hk. lia.
    - rewrite Zlength_cons in Hk.
      destruct (Z.eq_dec k 0) as [-> | Hneq].
      + simpl. reflexivity.
      + assert (0 < k) by lia.
        assert (Hk' : 0 <= k - 1 < Zlength rs) by lia.
        specialize (IH (k - 1) Hk').
        replace (k - 1 + 1) with k in IH by lia.
        replace (Z.to_nat (k + 1)) with (S (Z.to_nat k))
          by (rewrite Z2Nat.inj_add by lia; simpl; lia).
        replace (Z.to_nat k) with (S (Z.to_nat (k - 1)))
          by (replace k with ((k - 1) + 1) by lia;
              rewrite Z2Nat.inj_add by lia; simpl; lia).
        simpl.
        rewrite Znth_cons by lia.
        f_equal.
        destruct rs as [|a rs']; simpl in *.
        * lia.
        * replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) in IH
            by (replace k with ((k - 1) + 1) by lia;
                rewrite Z2Nat.inj_add by lia; simpl; lia).
          simpl in IH.
          exact IH.
  }
  assert (
    Hfilter_snoc_odd :
      forall (pref : list (list Z)) (cur : list Z),
        even_row_z_149 cur = false ->
        filter_even_rows_149 (pref ++ (cons cur (@nil (list Z)))) =
          filter_even_rows_149 pref).
  {
    intros pref.
    induction pref as [|x xs IH]; intros cur Hcur; simpl.
    - rewrite Hcur. reflexivity.
    - destruct (even_row_z_149 x); simpl; rewrite IH by exact Hcur; reflexivity.
  }
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst_pre i lst_size_pre row_ptr rows (Znth i rows (@nil Z))) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows (@nil Z))) (Znth i rows (@nil Z))) with
    (CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
      (Znth i rows (@nil Z))) in Hmerge.
  pose proof (Hmerge ltac:(lia)) as Hlemma.
  clear Hmerge.
  assert (
    Hreorder :
      CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows **
      (((lst_pre + i * sizeof(PTR)) # Ptr |-> row_ptr) **
       CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
         (Znth i rows (@nil Z)))
      |--
      ((lst_pre + i * 4) # Ptr |-> row_ptr) **
      CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
        (Znth i rows (@nil Z)) **
      CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
  {
    rewrite sizeof_ptr.
    cancel.
  }
  assert (
    Hmerge_current :
      CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows **
      (((lst_pre + i * sizeof(PTR)) # Ptr |-> row_ptr) **
       CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
         (Znth i rows (@nil Z)))
      |--
      CharPtrArray2.full lst_pre lst_size_pre
        (replace_Znth i (Znth i rows (@nil Z)) rows)).
  {
    etransitivity.
    - exact Hreorder.
    - exact Hlemma.
  }
  Exists output_rows_2.
  entailer!.
  - etransitivity.
    + exact Hmerge_current.
    + rewrite replace_Znth_Znth by lia.
      cancel.
  - destruct PreH16 as [Hrange Hstate].
    destruct PreH7 as [Hrowslen _].
    unfold filter_even_state_149, filter_even_prefix_149 in *.
    split; [lia |].
    rewrite Hstate.
    rewrite Hfirstn_succ by lia.
    rewrite Hfilter_snoc_odd by exact Hodd.
    reflexivity.
Qed.

Lemma proof_of_sorted_list_sum_return_wit_1 : sorted_list_sum_return_wit_1.
Proof.
  left.
  pre_process_default.
  assert (Hrowslen : Zlength rows = lst_size_pre).
  {
    destruct PreH10 as [Hrowslen _].
    exact Hrowslen.
  }
  assert (
    Hstring_of_list_length :
      forall l, String.length (string_of_list_z_149 l) = length l).
  {
    intro l.
    induction l as [|x xs IH]; simpl; auto.
  }
  assert (
    Heven_nat_z :
      forall l : list Z, Nat.even (length l) = Z.even (Zlength l)).
  {
    fix IH 1.
    intro l.
    destruct l as [|a [|b l']].
    - reflexivity.
    - simpl. reflexivity.
    - simpl.
      rewrite !Zlength_cons.
      rewrite Z.even_succ_succ.
      apply IH.
  }
  assert (
    Hhas_even_row :
      forall row, has_even_length (row_string_z_149 row) = even_row_z_149 row).
  {
    intro row.
    unfold has_even_length, row_string_z_149, even_row_z_149, row_len_z_149, string_length.
    rewrite Hstring_of_list_length.
    apply Heven_nat_z.
  }
  assert (
    Hrows_to_strings_filter :
      forall rs,
        rows_to_strings_z_149 (filter_even_rows_149 rs) =
          filter has_even_length (rows_to_strings_z_149 rs)).
  {
    intro rs.
    induction rs as [|row rs IH]; simpl.
    - reflexivity.
    - rewrite Hhas_even_row.
      destruct (even_row_z_149 row); simpl; rewrite IH; reflexivity.
  }
  assert (Hi_full : i = Zlength rows).
  {
    rewrite Hrowslen in *.
    lia.
  }
  assert (Hfiltered_rows :
    output_rows_2 = filter_even_prefix_149 rows (Zlength rows)).
  {
    destruct PreH18 as [_ Hstate].
    rewrite <- Hi_full.
    exact Hstate.
  }
  assert (Hfiltered_strings :
    rows_to_strings_z_149 output_rows_2 =
      filter has_even_length (rows_to_strings_z_149 rows)).
  {
    rewrite Hfiltered_rows.
    unfold filter_even_prefix_149.
    rewrite Zlength_correct.
    rewrite Nat2Z.id.
    rewrite firstn_all.
    apply Hrows_to_strings_filter.
  }
  assert (Hspec : problem_149_spec_z rows sorted_rows).
  {
    unfold problem_149_spec_z, problem_149_spec.
    split.
    - eapply Permutation_trans.
      + apply Permutation_sym.
        apply Permutation_map.
        exact PreH4.
      + rewrite <- Hfiltered_strings.
        apply Permutation_refl.
    - exact PreH3.
  }
  Exists sorted_ptrs.
  Exists sorted_rows.
  Exists output_size_2.
  Exists data_2.
  entailer!.
Qed.
