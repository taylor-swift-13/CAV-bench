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
From SimpleC.EE.CAV.verify_20260629_01373010401_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.verify_20260629_01373010401_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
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
  unfold all_prefixes_entail_wit_1; right; intros; pre_process.
  Exists (@nil (list Z)).
  unfold prefix_rows_heap_14, prefix_rows_state_14, prefix_rows_14, string_length.
  entailer!.
  all: subst retval; unfold string_length in *; try apply Zlength_nonneg; lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_2 : all_prefixes_entail_wit_2.
Proof.
  unfold all_prefixes_entail_wit_2.
  right.
  intros.
  pre_process.
  assert (Hpayload: prefix_row_payload_14 str_l i = sublist 0 (i + 1) (c_string str_l)).
  { subst n. unfold prefix_row_payload_14, c_string, string_length in *.
    rewrite sublist_split_app_l by lia.
    reflexivity. }
  assert (Hpayload_len: Zlength (prefix_row_payload_14 str_l i) = i + 1).
  { rewrite Hpayload. unfold c_string.
    rewrite sublist_split_app_l by (subst n; unfold string_length in *; lia).
    rewrite Zlength_sublist0; subst n; unfold string_length in *; lia. }
  assert (Hpayload_ascii: all_ascii (prefix_row_payload_14 str_l i)).
  { unfold valid_string in PreH4; destruct PreH4 as [Hascii Hnul].
    unfold all_ascii in *.
    intros k Hk.
    rewrite Hpayload in *.
    unfold c_string in *.
    rewrite sublist_split_app_l in * by (subst n; unfold string_length in *; lia).
    rewrite Znth_sublist0 by lia.
    apply Hascii.
    rewrite Zlength_sublist0 in Hk by (subst n; unfold string_length in *; lia).
    subst n; unfold string_length in *; lia. }
  Exists output_rows_2.
  sep_apply_l_atomic (CharArray.full_split_to_seg str_pre (i + 1) (string_length str_l + 1) (c_string str_l)).
  - entailer!; subst n; unfold string_length in *; lia.
  - sep_apply_l_atomic (CharArray.seg_to_full str_pre 0 (i + 1) (sublist 0 (i + 1) (c_string str_l))).
    sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg retval (i + 1) (i + 2)).
    + entailer!; lia.
    + sep_apply_l_atomic (CharArray.undef_seg_to_undef_full retval 0 (i + 1)).
      replace (str_pre + 0 * sizeof(CHAR)) with str_pre by lia.
      replace (retval + 0 * sizeof(CHAR)) with retval by lia.
      replace (i + 1 - 0) with (i + 1) by lia.
      rewrite <- Hpayload.
      entailer!.
Qed.

Lemma proof_of_all_prefixes_entail_wit_3 : all_prefixes_entail_wit_3.
Proof.
  unfold all_prefixes_entail_wit_3.
  right.
  intros.
  pre_process.
  assert (Hrow: prefix_row_14 str_l i = app (prefix_row_payload_14 str_l i) (cons 0 nil)).
  { unfold prefix_row_14, c_string, naive_C_Rules.c_string. reflexivity. }
  assert (Hrow_len: Zlength (prefix_row_14 str_l i) = i + 2).
  { rewrite Hrow. rewrite Zlength_app. rewrite PreH19. rewrite Zlength_cons. rewrite Zlength_nil. lia. }
  assert (Hsource: app (prefix_row_payload_14 str_l i) source_tail = c_string str_l).
  { rewrite PreH17, PreH18.
    rewrite <- (sublist_split 0 (string_length str_l + 1) (i + 1) (c_string str_l)).
    - rewrite sublist_self.
      + reflexivity.
      + unfold c_string, naive_C_Rules.c_string, string_length.
        rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. lia.
    - lia.
    - unfold c_string, naive_C_Rules.c_string, string_length.
      rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil.
      unfold naive_C_Rules.string_length in *. unfold string_length in *. lia. }
  assert (Hrows_next: prefix_rows_state_14 str_l (i + 1) (app output_rows_2 (cons (prefix_row_14 str_l i) nil))).
  { unfold prefix_rows_state_14 in *.
    destruct PreH16 as [Hrange Hrows].
    split.
    - unfold naive_C_Rules.string_length in *. unfold string_length in *. lia.
    - rewrite Hrows. unfold prefix_rows_14.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl. rewrite map_app. simpl. f_equal.
      unfold prefix_row_14, prefix_row_payload_14, c_string, naive_C_Rules.c_string.
      f_equal.
      unfold sublist. simpl.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct str_l; reflexivity. }
  assert (Hheap_app: forall ptrs rows cur0 row,
    Zlength ptrs = Zlength rows ->
    prefix_rows_heap_14 ptrs rows ** CharArray.full cur0 (Zlength row) row
    |-- prefix_rows_heap_14 (ptrs ++ cur0 :: nil) (rows ++ row :: nil)).
  { induction ptrs as [|p ps IH]; intros rows cur0 row Hlen.
    - destruct rows as [|r rs].
      + simpl. entailer!.
      + rewrite Zlength_nil in Hlen. rewrite Zlength_cons in Hlen.
        pose proof (Zlength_nonneg rs). lia.
    - destruct rows as [|r rs].
      + rewrite Zlength_cons in Hlen. rewrite Zlength_nil in Hlen.
        pose proof (Zlength_nonneg ps). lia.
      + simpl.
        sep_apply_left (IH rs cur0 row).
        * entailer!.
        * rewrite Zlength_cons in Hlen. rewrite Zlength_cons in Hlen. lia. }
  Exists output_ptrs_2 output_rows_2.
  replace (i + 1 + 1) with (Zlength (prefix_row_14 str_l i)) by lia.
  rewrite <- Hrow.
  sep_apply_left (Hheap_app output_ptrs_2 output_rows_2 cur (prefix_row_14 str_l i)).
  - sep_apply_l_atomic (CharArray.full_to_seg str_pre (i + 1) (prefix_row_payload_14 str_l i)).
    sep_apply_l_atomic (CharArray.seg_merge_to_full str_pre 0 (i + 1) (string_length str_l + 1) (prefix_row_payload_14 str_l i) source_tail).
    + entailer!; unfold naive_C_Rules.string_length in *; unfold string_length in *; lia.
    + replace (str_pre + 0 * sizeof(CHAR)) with str_pre by lia.
      replace (string_length str_l + 1 - 0) with (string_length str_l + 1) by lia.
      rewrite Hsource.
      entailer!.
      * rewrite Zlength_app_cons. rewrite PreH15. lia.
      * rewrite Zlength_app_cons. rewrite PreH14. lia.
  - rewrite PreH15, PreH14. reflexivity.
Qed.

Lemma proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Proof.
  unfold all_prefixes_return_wit_1.
  right.
  intros.
  pre_process.
  assert (Hlen_string_z: forall l,
    String.length (string_of_list_z_14 l) = length l).
  { induction l; simpl; auto. }
  assert (Hrow_payload_c_string: forall l,
    row_payload_z_14 (c_string l) = l).
  { intros l.
    unfold row_payload_z_14, c_string, naive_C_Rules.c_string.
    rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil.
    rewrite Zlength_correct.
    change (Z.succ 0) with 1.
    replace (Z.to_nat (Z.of_nat (length l) + 1 - 1)) with (length l) by lia.
    rewrite firstn_app.
    rewrite firstn_all2 by lia.
    replace (length l - length l)%nat with O by lia.
    simpl.
    rewrite app_nil_r.
    reflexivity. }
  assert (Hrow_string_c_string: forall l,
    row_string_z_14 (c_string l) = string_of_list_z_14 l).
  { intros l.
    unfold row_string_z_14.
    rewrite Hrow_payload_c_string.
    reflexivity. }
  assert (Hrows_to_strings_prefix_rows: forall s (m : nat),
    rows_to_strings_z_14 (prefix_rows_14 s (Z.of_nat m)) =
    map string_of_list_z_14 (prefix_payloads_nat_14 s m)).
  { intros s m.
    unfold rows_to_strings_z_14, prefix_rows_14.
    replace (Z.to_nat (Z.of_nat m)) with m by lia.
    rewrite map_map.
    apply map_ext.
    intros x.
    apply Hrow_string_c_string. }
  assert (Hprefix_payloads_nat_length: forall s (m : nat),
    length (prefix_payloads_nat_14 s m) = m).
  { intros s m.
    induction m; simpl; auto.
    rewrite app_length. simpl. lia. }
  assert (Hnth_prefix_payloads_nat: forall s (m k : nat),
    (k < m)%nat ->
    nth k (prefix_payloads_nat_14 s m) nil = firstn (S k) s).
  { intros s m.
    induction m; intros k Hk.
    - lia.
    - simpl.
      destruct (Nat.eq_dec k m) as [Heq | Hneq].
      + subst k.
        rewrite app_nth2.
        * rewrite Hprefix_payloads_nat_length.
          replace (m - m)%nat with O by lia.
          reflexivity.
        * rewrite Hprefix_payloads_nat_length. lia.
      + rewrite app_nth1.
        * apply IHm. lia.
        * rewrite Hprefix_payloads_nat_length. lia. }
  assert (Hsubstring_string_of_list_z_firstn: forall s (k : nat),
    (k <= length s)%nat ->
    substring 0 k (string_of_list_z_14 s) = string_of_list_z_14 (firstn k s)).
  { intros s k.
    revert s.
    induction k; intros s Hk.
    - destruct s; reflexivity.
    - destruct s as [|a s']; simpl in *.
      + lia.
      + rewrite IHk by lia.
        reflexivity. }
  assert (Hnth_map_prefix_payloads: forall s (m k : nat),
    (k < m)%nat ->
    nth k (map string_of_list_z_14 (prefix_payloads_nat_14 s m)) "0" =
    string_of_list_z_14 (firstn (S k) s)).
  { intros s m k Hk.
    rewrite (@nth_indep string (map string_of_list_z_14 (prefix_payloads_nat_14 s m)) k "0" (string_of_list_z_14 nil)).
    - rewrite (@map_nth (list Z) string string_of_list_z_14 (prefix_payloads_nat_14 s m) nil k).
      rewrite Hnth_prefix_payloads_nat by lia.
      reflexivity.
    - rewrite map_length. rewrite Hprefix_payloads_nat_length. lia. }
  assert (Hprefix_rows_spec: forall s,
    problem_14_spec_z s (prefix_rows_14 s (string_length s))).
  { intros s.
    unfold problem_14_spec_z, problem_14_spec.
    rewrite Hlen_string_z.
    unfold string_length, naive_C_Rules.string_length.
    rewrite Zlength_correct.
    replace (Z.to_nat (Z.of_nat (length s))) with (length s) by lia.
    rewrite Hrows_to_strings_prefix_rows.
    destruct (length s) eqn:Hlen.
    - left.
      split.
      + reflexivity.
      + simpl. reflexivity.
    - right.
      split.
      + lia.
      + split.
        * rewrite map_length. apply Hprefix_payloads_nat_length.
        * intros k Hk.
          rewrite Hnth_map_prefix_payloads by lia.
          split.
          -- rewrite Hlen_string_z.
             rewrite firstn_length.
             rewrite Hlen.
             replace (Nat.min (S k) (S n0)) with (S k) by lia.
             lia.
          -- apply prefix_correct.
             rewrite Hlen_string_z.
             rewrite firstn_length.
             rewrite Hlen.
             replace (Nat.min (S k) (S n0)) with (S k) by lia.
             apply Hsubstring_string_of_list_z_firstn.
             rewrite Hlen. lia. }
  assert (Hdone: i = string_length str_l) by lia.
  assert (Hspec: problem_14_spec_z str_l output_rows_2).
  { replace i with (string_length str_l) in PreH15 by lia.
    unfold prefix_rows_state_14 in PreH15.
    destruct PreH15 as [_ Hrows].
    rewrite Hrows.
    apply Hprefix_rows_spec. }
  replace i with (string_length str_l) in * by lia.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1 : all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  subst retval.
  unfold string_length.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Proof.
  unfold all_prefixes_partial_solve_wit_3_pure.
  left.
  intros.
  pre_process.
  split_pures.
  - dump_pre_spatial. subst retval. lia.
  - dump_pre_spatial. subst retval. unfold string_length. apply Zlength_nonneg.
Qed.
