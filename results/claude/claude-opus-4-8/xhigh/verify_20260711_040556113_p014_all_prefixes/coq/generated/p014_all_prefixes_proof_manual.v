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
From SimpleC.EE.CAV.verify_20260711_040556113_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.verify_20260711_040556113_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p014_all_prefixes.
Local Open Scope sac.

(* ==================================================================== *)
(*  Helper lemmas for p014_all_prefixes                                 *)
(* ==================================================================== *)

Local Open Scope Z_scope.

Lemma sublist0_firstn : forall {A : Type} (m : Z) (l : list A),
  sublist 0 m l = firstn (Z.to_nat m) l.
Proof.
  intros. unfold sublist. change (Z.to_nat 0) with 0%nat. rewrite skipn_O. reflexivity.
Qed.

(* length of prefix_payloads_nat_14 *)
Lemma prefix_payloads_nat_14_length : forall (s : list Z) (n : nat),
  length (prefix_payloads_nat_14 s n) = n.
Proof.
  induction n as [| k IH]; simpl.
  - reflexivity.
  - rewrite app_length, IH. simpl. lia.
Qed.

(* nth element of prefix_payloads_nat_14 *)
Lemma prefix_payloads_nat_14_nth : forall (s : list Z) (n : nat) (j : nat),
  (j < n)%nat ->
  nth j (prefix_payloads_nat_14 s n) nil = firstn (S j) s.
Proof.
  induction n as [| k IH]; intros j Hj; simpl.
  - lia.
  - assert (Hlen : length (prefix_payloads_nat_14 s k) = k) by apply prefix_payloads_nat_14_length.
    destruct (Nat.eq_dec j k) as [Heq | Hne].
    + subst j. rewrite app_nth2 by lia. rewrite Hlen, Nat.sub_diag. reflexivity.
    + rewrite app_nth1 by lia. apply IH. lia.
Qed.

Lemma Zlength_prefix_rows_14 : forall (s : list Z) (m : Z),
  0 <= m -> Zlength (prefix_rows_14 s m) = m.
Proof.
  intros s m Hm. unfold prefix_rows_14.
  rewrite Zlength_correct, map_length, prefix_payloads_nat_14_length.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma prefix_rows_14_snoc : forall (s : list Z) (i : Z),
  0 <= i ->
  prefix_rows_14 s (i + 1) = (prefix_rows_14 s i ++ (prefix_row_14 s i :: nil))%list.
Proof.
  intros s i Hi. unfold prefix_rows_14.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  replace (prefix_payloads_nat_14 s (S (Z.to_nat i)))
    with ((prefix_payloads_nat_14 s (Z.to_nat i) ++ firstn (S (Z.to_nat i)) s :: nil)%list)
    by reflexivity.
  rewrite map_app.
  f_equal.
  cbn [map].
  f_equal.
  unfold prefix_row_14, prefix_row_payload_14.
  rewrite sublist0_firstn.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  reflexivity.
Qed.

Lemma Zlength_prefix_row_14 : forall (s : list Z) (i : Z),
  0 <= i + 1 <= Zlength s ->
  Zlength (prefix_row_14 s i) = i + 2.
Proof.
  intros s i Hi. unfold prefix_row_14, prefix_row_payload_14, naive_C_Rules.c_string.
  rewrite (Zlength_app_cons (sublist 0 (i + 1) s) 0).
  rewrite (Zlength_sublist0 (i + 1) s) by lia. lia.
Qed.

Lemma app_payload_zero_is_prefix_row_14 : forall (s : list Z) (i : Z),
  (prefix_row_payload_14 s i ++ (0 :: nil))%list = prefix_row_14 s i.
Proof.
  intros. unfold prefix_row_14, naive_C_Rules.c_string. reflexivity.
Qed.

Lemma all_ascii_prefix_row_payload : forall (s : list Z) (i : Z),
  valid_string s -> 0 <= i + 1 <= Zlength s ->
  all_ascii (prefix_row_payload_14 s i).
Proof.
  intros s i [Hasc _] Hi. unfold all_ascii, prefix_row_payload_14 in *.
  intros j Hj. rewrite Zlength_sublist0 in Hj by lia.
  rewrite Znth_sublist0 by lia. apply Hasc. lia.
Qed.

Lemma Zlength_prefix_row_payload : forall (s : list Z) (i : Z),
  0 <= i + 1 <= Zlength s ->
  Zlength (prefix_row_payload_14 s i) = i + 1.
Proof.
  intros. unfold prefix_row_payload_14. rewrite Zlength_sublist0 by lia. lia.
Qed.

(* ---- separation-logic snoc lemma for the row heap ---- *)
Lemma prefix_rows_heap_14_snoc : forall (ptrs : list Z) (rows : list (list Z)) (p : Z) (row : list Z),
  Zlength ptrs = Zlength rows ->
  prefix_rows_heap_14 ptrs rows ** CharArray.full p (Zlength row) row
  |-- prefix_rows_heap_14 (ptrs ++ (p :: nil))%list (rows ++ (row :: nil))%list.
Proof.
  intros ptrs. induction ptrs as [| a ptrs' IH]; intros rows p row Hlen.
  - destruct rows as [| b rows'].
    + cbn [prefix_rows_heap_14 app]. entailer!.
    + rewrite Zlength_nil, Zlength_cons in Hlen. pose proof (Zlength_nonneg rows'). lia.
  - destruct rows as [| b rows'].
    + rewrite Zlength_nil, Zlength_cons in Hlen. pose proof (Zlength_nonneg ptrs'). lia.
    + assert (Hlen' : Zlength ptrs' = Zlength rows').
      { rewrite !Zlength_cons in Hlen. lia. }
      cbn [prefix_rows_heap_14 app].
      sep_apply (IH rows' p row Hlen').
      entailer!.
Qed.

(* ---- string_of_list_z_14 homomorphism lemmas ---- *)
Lemma string_of_list_z_14_length : forall (l : list Z),
  String.length (string_of_list_z_14 l) = length l.
Proof.
  induction l as [| c l' IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma string_of_list_z_14_app : forall (l1 l2 : list Z),
  string_of_list_z_14 (l1 ++ l2)%list
  = String.append (string_of_list_z_14 l1) (string_of_list_z_14 l2).
Proof.
  induction l1 as [| c l1' IH]; intro l2; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma prefix_append_self : forall (s1 s2 : string),
  prefix s1 (String.append s1 s2) = true.
Proof.
  induction s1 as [| a s1' IH]; intro s2.
  - destruct s2; reflexivity.
  - simpl. destruct (ascii_dec a a) as [_ | Hne]; [apply IH | exfalso; apply Hne; reflexivity].
Qed.

(* ---- row_payload / row_string of a c_string ---- *)
Lemma row_payload_c_string_14 : forall (pl : list Z),
  row_payload_z_14 (naive_C_Rules.c_string pl) = pl.
Proof.
  intros. unfold row_payload_z_14, naive_C_Rules.c_string.
  rewrite (Zlength_app_cons pl 0).
  replace (Zlength pl + 1 - 1) with (Zlength pl) by lia.
  rewrite Zlength_correct, Nat2Z.id.
  rewrite firstn_app. rewrite firstn_all. rewrite Nat.sub_diag. simpl.
  rewrite app_nil_r. reflexivity.
Qed.

Lemma row_string_c_string_14 : forall (pl : list Z),
  row_string_z_14 (naive_C_Rules.c_string pl) = string_of_list_z_14 pl.
Proof.
  intros. unfold row_string_z_14. rewrite row_payload_c_string_14. reflexivity.
Qed.

(* ---- CharArray seg<->full at offset 0, and c_string sublist facts ---- *)
Lemma char_seg0_to_full : forall (x n : Z) (l : list Z),
  CharArray.seg x 0 n l |-- CharArray.full x n l.
Proof.
  intros. sep_apply (CharArray.seg_to_full x 0 n l).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r. entailer!.
Qed.

Lemma char_undef_seg0_to_full : forall (x n : Z),
  CharArray.undef_seg x 0 n |-- CharArray.undef_full x n.
Proof.
  intros. sep_apply (CharArray.undef_seg_to_undef_full x 0 n).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r. entailer!.
Qed.

Lemma sublist0_c_string_14 : forall (s : list Z) (k : Z),
  0 <= k <= Zlength s ->
  sublist 0 k (c_string s) = sublist 0 k s.
Proof.
  intros s k Hk. unfold c_string.
  rewrite !sublist0_firstn.
  rewrite firstn_app.
  replace (Z.to_nat k - length s)%nat with 0%nat.
  2:{ rewrite Zlength_correct in Hk. lia. }
  simpl. rewrite app_nil_r. reflexivity.
Qed.

Lemma c_string_sublist_recombine_14 : forall (s : list Z) (i : Z),
  0 <= i + 1 <= Zlength s ->
  (sublist 0 (i + 1) (c_string s) ++ sublist (i + 1) (string_length s + 1) (c_string s))%list
  = c_string s.
Proof.
  intros s i Hi. unfold string_length in *.
  assert (Hcl : Zlength (c_string s) = Zlength s + 1).
  { unfold c_string. rewrite Zlength_app_cons. lia. }
  rewrite <- (sublist_split 0 (Zlength s + 1) (i + 1) (c_string s)) by lia.
  apply sublist_self. lia.
Qed.

(* ---- the main functional-correctness lemma ---- *)
Lemma problem_14_spec_z_prefix_rows_14 : forall (s : list Z),
  valid_string s ->
  problem_14_spec_z s (prefix_rows_14 s (string_length s)).
Proof.
  intros s Hvalid.
  unfold problem_14_spec_z, problem_14_spec.
  assert (Hout : rows_to_strings_z_14 (prefix_rows_14 s (string_length s))
                 = map string_of_list_z_14 (prefix_payloads_nat_14 s (length s))).
  { unfold rows_to_strings_z_14, prefix_rows_14, string_length.
    rewrite Zlength_correct, Nat2Z.id.
    rewrite map_map.
    apply map_ext. intros pl. apply row_string_c_string_14. }
  rewrite Hout.
  assert (Hlen_in : String.length (string_of_list_z_14 s) = length s)
    by apply string_of_list_z_14_length.
  destruct (length s) as [| m] eqn:Hm.
  - left. split.
    + exact Hlen_in.
    + reflexivity.
  - right. split; [| split].
    + rewrite Hlen_in. lia.
    + rewrite map_length, prefix_payloads_nat_14_length, Hlen_in. lia.
    + intros j Hj. rewrite Hlen_in in Hj.
      assert (Hnth : nth j (map string_of_list_z_14 (prefix_payloads_nat_14 s (S m))) "0"%string
                     = string_of_list_z_14 (firstn (S j) s)).
      { rewrite (nth_indep _ _ (string_of_list_z_14 nil)).
        2:{ rewrite map_length, prefix_payloads_nat_14_length. lia. }
        rewrite map_nth. rewrite prefix_payloads_nat_14_nth by lia. reflexivity. }
      rewrite Hnth. split.
      * rewrite string_of_list_z_14_length. rewrite firstn_length.
        rewrite Nat.min_l by lia. lia.
      * assert (Hsplit : string_of_list_z_14 s
                 = String.append (string_of_list_z_14 (firstn (S j) s))
                                 (string_of_list_z_14 (skipn (S j) s))).
        { rewrite <- string_of_list_z_14_app. rewrite firstn_skipn. reflexivity. }
        rewrite Hsplit. apply prefix_append_self.
Qed.

Lemma proof_of_all_prefixes_entail_wit_1 : all_prefixes_entail_wit_1.
Proof.
  unfold all_prefixes_entail_wit_1. right.
  intros str_l retval retval_2 retval_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  Exists (@nil (list Z)).
  unfold valid_prefixes_14 in PreH6.
  unfold string_length, naive_C_Rules.string_length in *.
  pose proof (Zlength_nonneg str_l).
  pose proof (@Zlength_nil Z).
  assert (Hstate : prefix_rows_state_14 str_l 0 (@nil (list Z))).
  { unfold prefix_rows_state_14, naive_C_Rules.string_length. split; [ lia | reflexivity ]. }
  cbn [prefix_rows_heap_14].
  entailer!.
Qed.

Lemma proof_of_all_prefixes_entail_wit_2 : all_prefixes_entail_wit_2.
Proof.
  unfold all_prefixes_entail_wit_2. right.
  intros str_l rows_2 ptrs_2 n i data out retval retval_2
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
    PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21.
  assert (HL : i + 1 <= Zlength str_l) by (unfold string_length in PreH3; lia).
  assert (Hzr : Zlength rows_2 = i).
  { unfold prefix_rows_state_14 in PreH21. destruct PreH21 as [_ Hrows].
    rewrite Hrows. apply Zlength_prefix_rows_14. lia. }
  Exists (app rows_2 (prefix_row_14 str_l i :: nil)).
  assert (Hstate : prefix_rows_state_14 str_l (i + 1) (app rows_2 (prefix_row_14 str_l i :: nil))).
  { unfold prefix_rows_state_14 in PreH21 |- *. destruct PreH21 as [Hb Hrows].
    split; [ unfold naive_C_Rules.string_length; lia | ].
    rewrite Hrows. rewrite <- prefix_rows_14_snoc by lia. reflexivity. }
  assert (Hzp : Zlength (app ptrs_2 (retval :: nil)) = i + 1)
    by (rewrite Zlength_app_cons; lia).
  rewrite (app_payload_zero_is_prefix_row_14 str_l i).
  replace (i + 1 + 1) with (Zlength (prefix_row_14 str_l i))
    by (rewrite Zlength_prefix_row_14 by lia; lia).
  sep_apply (prefix_rows_heap_14_snoc ptrs_2 rows_2 retval (prefix_row_14 str_l i)
             ltac:(rewrite Hzr; lia)).
  entailer!.
Qed.

Lemma proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Proof.
  unfold all_prefixes_return_wit_1. right.
  intros str_l rows ptrs n i data_2 out
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12.
  assert (Hi : i = string_length str_l) by lia.
  unfold prefix_rows_state_14 in PreH12. destruct PreH12 as [Hb Hrows].
  Exists ptrs rows.
  assert (Hzr : Zlength rows = string_length str_l).
  { rewrite Hrows, Hi. apply Zlength_prefix_rows_14. apply string_length_nonneg. }
  assert (Hspec : problem_14_spec_z str_l rows).
  { rewrite Hrows, Hi. apply problem_14_spec_z_prefix_rows_14. exact PreH3. }
  rewrite Hi in PreH11.
  rewrite Hi.
  entailer!.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1 : all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Proof.
  unfold all_prefixes_partial_solve_wit_3_pure. right.
  intros str_pre str_l retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  pose proof (string_length_nonneg str_l).
  entailer!.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_7_pure_split_goal_1 : all_prefixes_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_7_pure_split_goal_2 : all_prefixes_partial_solve_wit_7_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_7_pure_split_goal_3 : all_prefixes_partial_solve_wit_7_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_7_pure_split_goal_4 : all_prefixes_partial_solve_wit_7_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_7_pure : all_prefixes_partial_solve_wit_7_pure.
Proof.
  unfold all_prefixes_partial_solve_wit_7_pure. right.
  intros str_pre str_l rows ptrs n i data out retval
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
    PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21.
  assert (HL : 0 <= i + 1 <= Zlength str_l) by (unfold string_length in PreH8; lia).
  assert (Hasc : all_ascii (prefix_row_payload_14 str_l i))
    by (apply all_ascii_prefix_row_payload; [ exact PreH12 | exact HL ]).
  assert (Hzl : Zlength (prefix_row_payload_14 str_l i) = i + 1)
    by (apply Zlength_prefix_row_payload; exact HL).
  rewrite PreH20.
  entailer!.
Qed.

Lemma proof_of_all_prefixes_which_implies_wit_1_split_goal_spatial : all_prefixes_which_implies_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_all_prefixes_which_implies_wit_1 : all_prefixes_which_implies_wit_1.
Proof.
  unfold all_prefixes_which_implies_wit_1. right.
  intros str_l i str PreH1 PreH2 PreH3.
  assert (HL : 0 <= i + 1 <= Zlength str_l) by (unfold string_length in PreH3; lia).
  sep_apply (CharArray.full_split_to_seg str (i + 1) (string_length str_l + 1) (c_string str_l)
             ltac:(unfold string_length in *; lia)).
  sep_apply (char_seg0_to_full str (i + 1) (sublist 0 (i + 1) (c_string str_l))).
  rewrite (sublist0_c_string_14 str_l (i + 1)) by lia.
  unfold prefix_row_payload_14.
  entailer!.
Qed.

Lemma proof_of_all_prefixes_which_implies_wit_2_split_goal_spatial : all_prefixes_which_implies_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_all_prefixes_which_implies_wit_2 : all_prefixes_which_implies_wit_2.
Proof.
  unfold all_prefixes_which_implies_wit_2. right. intros i cur PreH1.
  sep_apply (CharArray.undef_full_to_undef_seg cur (i + 2)).
  sep_apply (CharArray.undef_seg_split_to_undef_seg cur 0 (i + 1) (i + 2) ltac:(lia)).
  sep_apply (char_undef_seg0_to_full cur (i + 1)).
  entailer!.
Qed.

Lemma proof_of_all_prefixes_which_implies_wit_3_split_goal_spatial : all_prefixes_which_implies_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_all_prefixes_which_implies_wit_3 : all_prefixes_which_implies_wit_3.
Proof.
  unfold all_prefixes_which_implies_wit_3. right.
  intros str_l i str PreH1 PreH2 PreH3.
  assert (HL : 0 <= i + 1 <= Zlength str_l) by (unfold string_length in PreH3; lia).
  unfold prefix_row_payload_14.
  rewrite <- (sublist0_c_string_14 str_l (i + 1)) by lia.
  sep_apply (CharArray.seg_to_full str (i + 1) (string_length str_l + 1)
             (sublist (i + 1) (string_length str_l + 1) (c_string str_l))).
  sep_apply (CharArray.full_merge_to_full str (i + 1) (string_length str_l + 1)
             (sublist 0 (i + 1) (c_string str_l))
             (sublist (i + 1) (string_length str_l + 1) (c_string str_l))
             ltac:(unfold string_length in *; lia)).
  rewrite (c_string_sublist_recombine_14 str_l i) by lia.
  entailer!.
Qed. 

