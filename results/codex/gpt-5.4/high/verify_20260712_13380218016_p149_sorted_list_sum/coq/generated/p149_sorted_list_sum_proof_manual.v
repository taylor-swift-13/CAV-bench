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
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260712_13380218016_p149_sorted_list_sum Require Import p149_sorted_list_sum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
From SimpleC.EE.CAV.verify_20260712_13380218016_p149_sorted_list_sum.deps Require Import p149_sorted_list_sum.
Local Open Scope sac.

Lemma proof_of_sorted_list_sum_entail_wit_1 : sorted_list_sum_entail_wit_1.
Proof.
  unfold sorted_list_sum_entail_wit_1.
  right.
  intros.
  Exists (@nil (list Z)).
  entailer!.
  unfold filter_even_state_149, filter_even_prefix_149.
  simpl.
  entailer!.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_2 : sorted_list_sum_entail_wit_2.
Proof.
  unfold sorted_list_sum_entail_wit_2.
  right.
  intros.
  Exists output_rows_2.
  entailer!.
  destruct PreH11 as [Hrows_len [_ Hall]].
  pose proof (Hall i ltac:(lia)) as Hrow.
  simpl in Hrow.
  destruct Hrow as [Hcstr [Hvalid Hlt]].
  assert (Hi_range : 0 <= i < Zlength rows) by lia.
  assert (Hlen_row :
    Zlength (Znth i rows []) =
    string_length (row_payload_z_149 (Znth i rows [])) + 1).
  {
    rewrite Hcstr at 1.
    unfold string_lib.c_string, string_lib.string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  }
  replace
    (string_length (row_payload_z_149 (Znth i rows [])) + 1)
    with (Zlength (Znth i rows []))
    by lia.
  replace
    (Znth i rows __default__List_Z)
    with (Znth i rows [])
    by (apply Znth_indep; exact Hi_range).
  replace
    (c_string (row_payload_z_149 (Znth i rows [])))
    with (Znth i rows [])
    by exact Hcstr.
  entailer!.
  - destruct PreH11 as [_ [_ Hall0]].
    pose proof (Hall0 i ltac:(lia)) as Hrow0.
    simpl in Hrow0.
    destruct Hrow0 as [Hcstr0 [_ _]].
    rewrite Hcstr0 at 1.
    unfold string_lib.c_string, string_lib.string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - destruct PreH11 as [_ [_ Hall0]].
    pose proof (Hall0 i ltac:(lia)) as Hrow0.
    simpl in Hrow0.
    tauto.
  - destruct PreH11 as [_ [_ Hall0]].
    pose proof (Hall0 i ltac:(lia)) as Hrow0.
    simpl in Hrow0.
    tauto.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_3 : sorted_list_sum_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_4 : sorted_list_sum_entail_wit_4.
Proof.
  unfold sorted_list_sum_entail_wit_4.
  right.
  intros.
  Exists (output_rows_2 ++ [Znth i rows nil]).
  Exists output_rows_2.
  entailer!.
  assert (Hfirstn_step :
    firstn (Z.to_nat (i + 1)) rows =
    firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
  {
    assert (Hnatlt : (Z.to_nat i < length rows)%nat).
    {
      destruct PreH12 as [Hrows_len _].
      assert (Hzlt : i < Zlength rows) by lia.
      apply Z2Nat.inj_lt in Hzlt; try apply Zlength_nonneg; try lia.
      rewrite Zlength_correct in Hzlt.
      rewrite Nat2Z.id in Hzlt.
      exact Hzlt.
    }
    assert (Hfirstn_nat :
      forall (l : list (list Z)) n,
        (n < length l)%nat ->
        firstn (S n) l = firstn n l ++ [nth n l nil]).
    {
      intros l.
      induction l as [|x l IH]; intros [|n] Hlt; simpl in *.
      - inversion Hlt.
      - inversion Hlt.
      - reflexivity.
      - f_equal.
        apply IH.
        lia.
    }
    specialize (Hfirstn_nat rows (Z.to_nat i) Hnatlt).
    replace (S (Z.to_nat i)) with (Z.to_nat (i + 1)) in Hfirstn_nat by lia.
    replace (nth (Z.to_nat i) rows nil) with (Znth i rows nil) in Hfirstn_nat
      by reflexivity.
    exact Hfirstn_nat.
  }
  assert (Heven_row : Z.even (row_len_z_149 (Znth i rows nil)) = true).
  {
    unfold row_len_z_149.
    rewrite <- PreH2.
    apply Zeven_bool_iff.
    apply Zeven_ex_iff.
    apply Z.rem_divide in PreH1; [| lia].
    destruct PreH1 as [k Hk].
    exists k.
    lia.
  }
  assert (Hfilter_take :
    forall prefix row,
      Z.even (row_len_z_149 row) = true ->
      filter_even_rows_149 (prefix ++ [row]) =
      filter_even_rows_149 prefix ++ [row]).
  {
    intros prefix row Heven.
    unfold row_len_z_149, even_row_z_149 in Heven |- *.
    induction prefix as [|a prefix IH]; simpl.
    - unfold even_row_z_149, row_len_z_149.
      rewrite Heven.
      reflexivity.
    - destruct (even_row_z_149 a); simpl;
        rewrite IH; reflexivity.
  }
  unfold filter_even_step_take_149.
  split; [reflexivity |].
  unfold filter_even_state_149, filter_even_prefix_149 in *.
  destruct PreH12 as [Hrows_len _].
  destruct PreH14 as [[? ?] Hstate].
  subst output_rows_2.
  split; [lia |].
  rewrite Hfirstn_step.
  rewrite Hfilter_take by exact Heven_row.
  reflexivity.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_5 : sorted_list_sum_entail_wit_5.
Proof.
  unfold sorted_list_sum_entail_wit_5.
  right.
  intros.
  Exists output_rows_next.
  entailer!.
  destruct PreH11 as [Hrows_len _].
  destruct PreH14 as [Hnext_eq Hnext_state].
  destruct Hnext_state as [[? ?] Hnext_filter].
  subst output_rows_next.
  entailer!.
  repeat split; try assumption.
  - lia.
  - lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - exact Hnext_filter.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_6 : sorted_list_sum_entail_wit_6.
Proof.
  unfold sorted_list_sum_entail_wit_6.
  right.
  intros.
  Exists output_rows_2.
  entailer!.
  assert (Hfirstn_step :
    firstn (Z.to_nat (i + 1)) rows =
    firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
  {
    assert (Hnatlt : (Z.to_nat i < length rows)%nat).
    {
      destruct PreH12 as [Hrows_len _].
      assert (Hzlt : i < Zlength rows) by lia.
      apply Z2Nat.inj_lt in Hzlt; try apply Zlength_nonneg; try lia.
      rewrite Zlength_correct in Hzlt.
      rewrite Nat2Z.id in Hzlt.
      exact Hzlt.
    }
    assert (Hfirstn_nat :
      forall (l : list (list Z)) n,
        (n < length l)%nat ->
        firstn (S n) l = firstn n l ++ [nth n l nil]).
    {
      intros l.
      induction l as [|x l IH]; intros [|n] Hlt; simpl in *.
      - inversion Hlt.
      - inversion Hlt.
      - reflexivity.
      - f_equal.
        apply IH.
        lia.
    }
    specialize (Hfirstn_nat rows (Z.to_nat i) Hnatlt).
    replace (S (Z.to_nat i)) with (Z.to_nat (i + 1)) in Hfirstn_nat by lia.
    replace (nth (Z.to_nat i) rows nil) with (Znth i rows nil) in Hfirstn_nat
      by reflexivity.
    exact Hfirstn_nat.
  }
  assert (Hodd_row : Z.even (row_len_z_149 (Znth i rows nil)) = false).
  {
    unfold row_len_z_149.
    rewrite <- PreH2.
    destruct (Z.even retval) eqn:Heven; [| reflexivity].
    apply Z.even_spec in Heven.
    destruct Heven as [k Hk].
    exfalso.
    rewrite Hk in PreH1.
    rewrite Z.rem_mul in PreH1 by lia.
    contradiction.
  }
  assert (Hfilter_keep :
    forall prefix row,
      Z.even (row_len_z_149 row) = false ->
      filter_even_rows_149 (prefix ++ [row]) =
      filter_even_rows_149 prefix).
  {
    intros prefix row Hodd.
    unfold row_len_z_149, even_row_z_149 in Hodd |- *.
    induction prefix as [|a prefix IH]; simpl.
    - unfold even_row_z_149, row_len_z_149.
      rewrite Hodd.
      reflexivity.
    - destruct (even_row_z_149 a); simpl;
        rewrite IH; reflexivity.
  }
  unfold filter_even_step_keep_149, filter_even_state_149, filter_even_prefix_149 in *.
  destruct PreH12 as [Hrows_len _].
  destruct PreH14 as [[? ?] Hstate].
  subst output_rows_2.
  split; [lia |].
  rewrite Hfirstn_step.
  rewrite Hfilter_keep by exact Hodd_row.
  reflexivity.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_7 : sorted_list_sum_entail_wit_7.
Proof.
  unfold sorted_list_sum_entail_wit_7.
  right.
  intros.
  Exists output_rows_2.
  entailer!.
  split.
  - lia.
  - split.
    + exact PreH5.
    + split.
      * exact PreH6.
      * split.
        { exact PreH8. }
        split.
        { exact PreH10. }
        split.
        { exact PreH11. }
        split.
        { exact PreH13. }
        entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_8_1 : sorted_list_sum_entail_wit_8_1.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_8_2 : sorted_list_sum_entail_wit_8_2.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_9 : sorted_list_sum_entail_wit_9.
Proof.
  unfold sorted_list_sum_entail_wit_9.
  right.
  intros.
  Exists sorted_rows_2.
  Exists output_rows.
  entailer!.
  assert (Hstrings_len :
    forall payload,
      length (string_of_list_z_149 payload) = length payload).
  {
    intros payload.
    induction payload as [|x payload IH]; simpl; congruence.
  }
  assert (Heven_nat_z :
    forall n,
      Nat.even n = Z.even (Z.of_nat n)).
  {
    intros n.
    induction n as [|n IH]; simpl.
    - reflexivity.
    - rewrite Nat.even_succ.
      replace (Z.of_nat (S n)) with (Z.succ (Z.of_nat n)) by lia.
      rewrite Z.even_succ.
      rewrite IH.
      destruct (Nat.even n); reflexivity.
  }
  assert (Hmap_filter :
    rows_to_strings_z_149 (filter_even_prefix_149 rows (Zlength rows)) =
    filter has_even_length (rows_to_strings_z_149 rows)).
  {
    unfold filter_even_prefix_149.
    rewrite Zlength_correct.
    rewrite firstn_all2 by lia.
    induction rows as [|row rows IH]; simpl.
    - reflexivity.
    - assert (Hparity :
        has_even_length (row_string_z_149 row) =
        Z.even (row_len_z_149 row)).
      {
        unfold has_even_length, row_string_z_149, row_len_z_149.
        rewrite Hstrings_len.
        rewrite Zlength_correct.
        symmetry.
        apply Heven_nat_z.
      }
      rewrite Hparity.
      destruct (Z.even (row_len_z_149 row)); simpl; rewrite IH; reflexivity.
  }
  unfold rows_length, ptrs_length, problem_149_spec_z_of_sorted_prefix,
    problem_149_spec_z, problem_149_spec, string_rows_sorted_149 in *.
  split.
  - rewrite PreH1. reflexivity.
  - split.
    + rewrite PreH1. reflexivity.
    + split.
      * rewrite PreH2. reflexivity.
      * split.
        { exact PreH12. }
        split.
        { exact PreH3. }
        split.
        { exact PreH4. }
        split.
        { intros HP HS.
          split.
          - rewrite <- Hmap_filter.
            apply Permutation_map.
            exact HP.
          - exact HS.
        }
        entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_10 : sorted_list_sum_entail_wit_10.
Proof.
  pre_process.
  Exists sorted_ptrs_2.
  Exists sorted_rows_2.
  Exists filtered_rows_2.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_return_wit_1 : sorted_list_sum_return_wit_1.
Proof.
  unfold sorted_list_sum_return_wit_1.
  right.
  intros.
  Exists sorted_ptrs.
  Exists sorted_rows.
  entailer!.
  unfold problem_149_spec_z_of_sorted_prefix in PreH13.
  exact (PreH13 PreH12 PreH11).
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_1 : sorted_list_sum_partial_solve_wit_1.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_2_pure : sorted_list_sum_partial_solve_wit_2_pure.
Proof.
  pre_process.
  destruct PreH4 as [_ [Hlt _]].
  entailer!.
  lia.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_2 : sorted_list_sum_partial_solve_wit_2.
Proof.
  intros _.
  unfold sorted_list_sum_partial_solve_wit_2_aux.
  intros.
  destruct PreH4 as [_ [Hlt _]].
  entailer!.
  lia.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_3_pure : sorted_list_sum_partial_solve_wit_3_pure.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_3 : sorted_list_sum_partial_solve_wit_3.
Proof.
  intros _.
  unfold sorted_list_sum_partial_solve_wit_3_aux.
  intros.
  entailer!.
  split.
  - apply string_length_nonneg.
  - repeat split; try assumption.
    entailer!.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_4 : sorted_list_sum_partial_solve_wit_4.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_5_pure : sorted_list_sum_partial_solve_wit_5_pure.
Proof.
  unfold sorted_list_sum_partial_solve_wit_5_pure.
  right.
  intros.
  destruct PreH18 as [_ [Hlt _]].
  destruct PreH20 as [[? ?] Hstate].
  entailer!.
  split.
  - exact Hlt.
  - split.
    + unfold rows_length.
      rewrite <- Hstate.
      reflexivity.
    + unfold ptrs_length.
      exact PreH15.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_5 : sorted_list_sum_partial_solve_wit_5.
Proof.
  intros _.
  unfold sorted_list_sum_partial_solve_wit_5_aux.
  intros.
  destruct PreH10 as [_ [Hlt _]].
  destruct PreH12 as [[? ?] Hstate].
  entailer!.
  repeat split; try assumption.
  - lia.
  - reflexivity.
  - unfold ptrs_length.
    exact PreH7.
  - unfold rows_length.
    rewrite <- Hstate.
    reflexivity.
Qed.
