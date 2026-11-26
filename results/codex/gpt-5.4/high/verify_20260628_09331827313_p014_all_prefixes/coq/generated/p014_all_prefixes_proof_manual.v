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
From SimpleC.EE.CAV.verify_20260628_09331827313_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.verify_20260628_09331827313_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p014_all_prefixes.
Local Open Scope sac.

Lemma proof_of_all_prefixes_entail_wit_1 : all_prefixes_entail_wit_1.
Proof.
  left. intros.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  unfold store_string, prefix_rows_state_14, prefix_rows_heap_14.
  sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 retval).
  rewrite (PtrArray.seg_empty retval_3 0 0).
  entailer!.
  - apply string_length_nonneg.
  - rewrite PreH3. apply string_length_nonneg.
  - rewrite PreH3. apply string_length_nonneg.
Qed.

Lemma proof_of_all_prefixes_entail_wit_3_split_goal_spatial : all_prefixes_entail_wit_3_split_goal_spatial.
Proof.
  unfold all_prefixes_entail_wit_3_split_goal_spatial.
  intros.
  unfold store_string.
  entailer!.
Qed.

Lemma proof_of_all_prefixes_entail_wit_3 : all_prefixes_entail_wit_3.
Proof.
  unfold all_prefixes_entail_wit_3.
  left. intros.
  unfold store_string.
  entailer!; lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_7 : all_prefixes_entail_wit_7.
Proof.
  unfold all_prefixes_entail_wit_7.
  right. intros.
  Exists output_rows_2.
  change (sublist 0 0 str_l) with (@nil Z).
  entailer!; lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_8 : all_prefixes_entail_wit_8.
Proof.
  unfold all_prefixes_entail_wit_8.
  left. intros.
  Exists output_ptrs_2.
  Exists output_rows_2.
  assert (Hz : Znth j (c_string str_l) 0 = Znth j str_l 0).
  { rewrite c_string_Znth_inside by lia. reflexivity. }
  replace (sublist 0 (j + 1) str_l) with (app (sublist 0 j str_l) (cons (Znth j str_l 0) nil)).
  2: {
    symmetry. apply helper_sublist_snoc_Z.
    unfold string_length in PreH16. rewrite PreH16. split; lia.
  }
  rewrite <- Hz.
  unfold store_string.
  entailer!; lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_9 : all_prefixes_entail_wit_9.
Proof.
  unfold all_prefixes_entail_wit_9.
  right. intros.
  assert (Hj : j = i + 1) by lia.
  subst j.
  set (row := c_string (sublist 0 (i + 1) str_l)).
  Exists (app output_rows_2 (cons row nil)).
  assert (Hstep_rows :
    prefix_rows_14 str_l (i + 1) =
    app (prefix_rows_14 str_l i) (cons row nil)).
  {
    subst row.
    unfold prefix_rows_14.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    rewrite map_app.
    simpl.
    f_equal.
    unfold sublist.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    reflexivity.
  }
  assert (Hheap_append :
    CharArray.full cur (Zlength row) row ** prefix_rows_heap_14 output_ptrs_2 output_rows_2
    |-- prefix_rows_heap_14 (app output_ptrs_2 (cons cur nil))
         (app output_rows_2 (cons row nil))).
  {
    assert (Hgeneric : forall ps rs,
      Zlength ps = Zlength rs ->
      CharArray.full cur (Zlength row) row ** prefix_rows_heap_14 ps rs
      |-- prefix_rows_heap_14 (app ps (cons cur nil)) (app rs (cons row nil))).
    {
      induction ps as [|p ps IH]; intros rs Hlen.
      - destruct rs as [|r rs].
        + simpl. entailer!.
        + rewrite Zlength_cons, Zlength_nil in Hlen.
          pose proof (Zlength_nonneg rs).
          lia.
      - destruct rs as [|r rs].
        + rewrite Zlength_cons, Zlength_nil in Hlen.
          pose proof (Zlength_nonneg ps).
          lia.
        + simpl in Hlen.
          rewrite !Zlength_cons in Hlen.
          simpl.
          cancel (CharArray.full p (Zlength r) r).
          apply IH.
          lia.
    }
    apply Hgeneric.
    rewrite PreH20, PreH19.
    reflexivity.
  }
  unfold prefix_rows_state_14 in PreH21.
  destruct PreH21 as [Hrange Hrows].
  subst output_rows_2.
  unfold prefix_rows_state_14.
  rewrite Hstep_rows.
  split_pure_spatial.
  - subst row.
    change (sublist 0 (i + 1) str_l +:: 0)
      with (c_string (sublist 0 (i + 1) str_l)).
    replace (i + 1 + 1) with (Zlength (c_string (sublist 0 (i + 1) str_l))).
    2: {
      unfold c_string.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite Zlength_sublist0.
      2: {
        split.
        - lia.
        - unfold string_length in PreH17.
          lia.
      }
      lia.
    }
    apply Hheap_append.
  - split_pures.
    + entailer!; lia.
    + entailer!; lia.
    + entailer!.
    + entailer!.
    + entailer!.
    + entailer!.
    + entailer!.
    + entailer!.
    + entailer!.
    + entailer!.
    + entailer!.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH19.
      lia.
    + entailer!.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH20.
      lia.
    + entailer!.
      unfold string_length in *.
      change (naive_C_Rules.string_length str_l) with (Zlength str_l).
      rewrite PreH17.
      lia.
Qed.

Lemma proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Proof.
  unfold all_prefixes_return_wit_1.
  right. intros.
  assert (Hi : i = n) by lia.
  subst i.
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold prefix_rows_state_14 in PreH16.
  destruct PreH16 as [Hrange Hrows].
  rewrite Hrows in *.
  assert (Hstring_app : forall a b,
    string_of_list_z_14 (app a b) =
    (string_of_list_z_14 a ++ string_of_list_z_14 b)%string).
  {
    intros a b.
    induction a as [|x xs IH].
    - reflexivity.
    - simpl. rewrite IH. reflexivity.
  }
  assert (Hstring_len : forall l,
    String.length (string_of_list_z_14 l) = length l).
  {
    intros l.
    induction l as [|x xs IH].
    - reflexivity.
    - simpl. lia.
  }
  assert (Hrow_string : forall payload,
    row_string_z_14 (c_string payload) = string_of_list_z_14 payload).
  {
    intros payload.
    assert (Hpayload_row : row_payload_z_14 (c_string payload) = payload).
    {
      unfold row_payload_z_14, c_string.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      replace (Zlength payload + Z.succ 0 - 1) with (Zlength payload) by lia.
      change (firstn (Z.to_nat (Zlength payload)) (payload ++ 0 :: nil))
        with (sublist 0 (Zlength payload) (payload ++ 0 :: nil)).
      apply sublist_app_exact1.
    }
    unfold row_string_z_14.
    rewrite Hpayload_row.
    reflexivity.
  }
  assert (Hrows_strings : forall m,
    rows_to_strings_z_14 (prefix_rows_14 str_l m) =
    map string_of_list_z_14 (prefix_payloads_nat_14 str_l (Z.to_nat m))).
  {
    intros m.
    unfold rows_to_strings_z_14, prefix_rows_14.
    rewrite map_map.
    apply map_ext.
    intros payload.
    apply Hrow_string.
  }
  assert (Hpayload_length : forall m,
    length (prefix_payloads_nat_14 str_l m) = m).
  {
    intros m.
    induction m as [|m IH].
    - reflexivity.
    - simpl. rewrite app_length, IH. simpl. lia.
  }
  assert (Hpayload_nth : forall m k,
    (k < m)%nat ->
    nth k (prefix_payloads_nat_14 str_l m) nil = firstn (S k) str_l).
  {
    intros m.
    induction m as [|m IH]; intros k Hk.
    - lia.
    - simpl.
      destruct (Nat.lt_ge_cases k m) as [Hlt|Hge].
      + rewrite app_nth1.
        * apply IH. exact Hlt.
        * rewrite Hpayload_length. lia.
      + assert (k = m) by lia.
        subst k.
        rewrite app_nth2.
        * rewrite Hpayload_length.
          replace (m - m)%nat with 0%nat by lia.
          simpl.
          reflexivity.
        * rewrite Hpayload_length. lia.
  }
  assert (Hprefix_string : forall pref suf,
    prefix (string_of_list_z_14 pref)
      (string_of_list_z_14 (app pref suf)) = true).
  {
    intros pref suf.
    induction pref as [|x xs IH].
    - simpl. destruct (string_of_list_z_14 suf); reflexivity.
    - simpl.
      destruct (ascii_dec (ascii_of_z_14 x) (ascii_of_z_14 x)).
      + exact IH.
      + contradiction.
  }
  assert (Hspec : problem_14_spec_z str_l
    (prefix_rows_14 str_l (string_length str_l))).
  {
    unfold problem_14_spec_z, problem_14_spec.
    rewrite Hrows_strings.
    destruct str_l as [|a rest].
    - left. simpl. split; reflexivity.
    - right.
      split.
      + simpl. lia.
      + split.
        * rewrite map_length, Hpayload_length.
          rewrite Hstring_len.
          unfold string_length.
          rewrite Zlength_correct.
          simpl.
          lia.
        * intros k Hk.
          rewrite nth_indep with (d' := string_of_list_z_14 nil).
          2: {
            assert (Hk' : (k < S (length rest))%nat).
            {
              rewrite Hstring_len in Hk.
              simpl in Hk.
              exact Hk.
            }
            rewrite map_length, Hpayload_length.
            unfold string_length.
            rewrite Zlength_correct.
            simpl.
            lia.
          }
          rewrite map_nth.
          rewrite Hpayload_nth.
          2: {
            assert (Hk' : (k < S (length rest))%nat).
            {
              rewrite Hstring_len in Hk.
              simpl in Hk.
              exact Hk.
            }
            rewrite Hstring_len in Hk.
            unfold string_length.
            rewrite Zlength_correct.
            simpl.
            lia.
          }
          split.
          -- rewrite Hstring_len.
            rewrite firstn_length.
            rewrite Nat.min_l.
            2: {
              simpl in Hk.
              lia.
            }
            simpl in Hk.
            lia.
          -- rewrite <- (firstn_skipn (S k) (a :: rest)) at 1.
            rewrite Hstring_app.
            apply Hprefix_string.
  }
  assert (Hspec_n : problem_14_spec_z str_l (prefix_rows_14 str_l n)).
  {
    rewrite <- PreH12.
    exact Hspec.
  }
  split_pure_spatial.
  - rewrite PreH12.
    cancel.
  - split_pures.
    + entailer!.
      symmetry.
      exact PreH12.
    + entailer!.
    + entailer!.
    + entailer!.
      rewrite PreH12.
      exact PreH13.
    + entailer!.
      rewrite PreH12.
      exact PreH14.
    + entailer!.
      exact Hspec_n.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1 : all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Proof.
  unfold all_prefixes_partial_solve_wit_3_pure_split_goal_1.
  intros.
  entailer!.
  rewrite PreH4.
  apply string_length_nonneg.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Proof.
  unfold all_prefixes_partial_solve_wit_3_pure.
  left. intros.
  entailer!.
  rewrite PreH2.
  apply string_length_nonneg.
Qed.
