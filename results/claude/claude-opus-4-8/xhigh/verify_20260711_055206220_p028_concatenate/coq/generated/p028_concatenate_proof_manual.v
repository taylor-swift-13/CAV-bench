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
From SimpleC.EE.CAV.verify_20260711_055206220_p028_concatenate Require Import p028_concatenate_goal.
From SimpleC.EE.CAV.verify_20260711_055206220_p028_concatenate Require Import p028_concatenate_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p028_concatenate.
Local Open Scope sac.

(* ===== pure list / firstn helpers ===== *)

Lemma firstn_S_snoc : forall {A} (d : A) (n : nat) (l : list A),
  (n < length l)%nat ->
  firstn (S n) l = (firstn n l ++ (nth n l d :: nil))%list.
Proof.
  induction n; intros; destruct l; simpl in *; try lia.
  - reflexivity.
  - f_equal. apply IHn. lia.
Qed.

Lemma concat_rows_payload_app : forall (l1 l2 : list (list Z)),
  concat_rows_payload_28 (l1 ++ l2)%list =
  (concat_rows_payload_28 l1 ++ concat_rows_payload_28 l2)%list.
Proof.
  induction l1; intros; simpl.
  - reflexivity.
  - rewrite IHl1. rewrite app_assoc. reflexivity.
Qed.

Lemma concat_prefix_payload_0 : forall rows,
  concat_prefix_payload_28 rows 0 = nil.
Proof. intros. unfold concat_prefix_payload_28. simpl. reflexivity. Qed.

Lemma concat_prefix_len_0 : forall rows,
  concat_prefix_len_28 rows 0 = 0.
Proof.
  intros. unfold concat_prefix_len_28. rewrite concat_prefix_payload_0.
  rewrite Zlength_nil. reflexivity.
Qed.

Lemma concat_prefix_payload_step : forall rows i,
  0 <= i < Zlength rows ->
  concat_prefix_payload_28 rows (i + 1) =
  (concat_prefix_payload_28 rows i ++ row_payload_z_28 (Znth i rows nil))%list.
Proof.
  intros rows i Hi. unfold concat_prefix_payload_28.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite (firstn_S_snoc nil (Z.to_nat i) rows).
  2:{ rewrite Zlength_correct in Hi. lia. }
  rewrite concat_rows_payload_app.
  unfold Znth. simpl. rewrite app_nil_r. reflexivity.
Qed.

Lemma concat_prefix_len_step : forall rows i,
  0 <= i < Zlength rows ->
  concat_prefix_len_28 rows (i + 1) =
  concat_prefix_len_28 rows i + Zlength (row_payload_z_28 (Znth i rows nil)).
Proof.
  intros rows i Hi. unfold concat_prefix_len_28.
  rewrite concat_prefix_payload_step by lia.
  rewrite Zlength_app. reflexivity.
Qed.

Lemma concat_prefix_len_nonneg : forall rows k,
  0 <= concat_prefix_len_28 rows k.
Proof. intros. unfold concat_prefix_len_28. apply Zlength_nonneg. Qed.

Lemma concat_prefix_len_mono : forall rows a b,
  0 <= a <= b ->
  concat_prefix_len_28 rows a <= concat_prefix_len_28 rows b.
Proof.
  intros rows a b Hab. unfold concat_prefix_len_28, concat_prefix_payload_28.
  assert (Hsplit: firstn (Z.to_nat b) rows =
    (firstn (Z.to_nat a) rows ++ skipn (Z.to_nat a) (firstn (Z.to_nat b) rows))%list).
  { pose proof (firstn_skipn (Z.to_nat a) (firstn (Z.to_nat b) rows)) as HFS.
    rewrite firstn_firstn in HFS.
    replace (Nat.min (Z.to_nat a) (Z.to_nat b)) with (Z.to_nat a) in HFS by lia.
    symmetry. exact HFS. }
  rewrite Hsplit. rewrite concat_rows_payload_app. rewrite Zlength_app.
  pose proof (Zlength_nonneg
    (concat_rows_payload_28 (skipn (Z.to_nat a) (firstn (Z.to_nat b) rows)))).
  lia.
Qed.

Lemma concat_prefix_payload_full : forall rows,
  concat_prefix_payload_28 rows (Zlength rows) = concat_rows_payload_28 rows.
Proof.
  intros. unfold concat_prefix_payload_28.
  rewrite Zlength_correct. rewrite Nat2Z.id. rewrite firstn_all. reflexivity.
Qed.

(* ===== string_of_list_z homomorphism / spec ===== *)

Lemma append_empty_r : forall s, (s ++ "")%string = s.
Proof. induction s; simpl. reflexivity. rewrite IHs. reflexivity. Qed.

Lemma string_of_list_z_28_app : forall a b,
  string_of_list_z_28 (a ++ b)%list =
  (string_of_list_z_28 a ++ string_of_list_z_28 b)%string.
Proof.
  induction a; intros; simpl.
  - reflexivity.
  - rewrite IHa. reflexivity.
Qed.

Lemma concat_empty_cons : forall x xs,
  String.concat "" (x :: xs) = (x ++ String.concat "" xs)%string.
Proof.
  intros. destruct xs; simpl.
  - rewrite append_empty_r. reflexivity.
  - reflexivity.
Qed.

Lemma concat_spec_homomorphism : forall rows,
  String.concat "" (rows_to_strings_z_28 rows) =
  string_of_list_z_28 (concat_rows_payload_28 rows).
Proof.
  induction rows; intros.
  - simpl. reflexivity.
  - unfold rows_to_strings_z_28. simpl map.
    rewrite concat_empty_cons.
    change (map row_string_z_28 rows) with (rows_to_strings_z_28 rows).
    rewrite IHrows.
    unfold row_string_z_28.
    rewrite <- string_of_list_z_28_app.
    simpl concat_rows_payload_28. reflexivity.
Qed.

Lemma problem_28_spec_z_final : forall rows,
  problem_28_spec_z rows (concat_rows_payload_28 rows).
Proof.
  intros. unfold problem_28_spec_z, problem_28_spec.
  rewrite concat_spec_homomorphism. reflexivity.
Qed.

(* ===== rows_well_formed per-index facts ===== *)

Lemma rows_wf_Zlength : forall rows n,
  rows_well_formed_28 rows n -> Zlength rows = n.
Proof. intros. destruct H as [H _]. exact H. Qed.

Lemma rows_wf_row : forall rows n i,
  rows_well_formed_28 rows n -> 0 <= i < n ->
  Znth i rows nil = c_string (row_payload_z_28 (Znth i rows nil)).
Proof.
  intros. destruct H as [_ H]. destruct (H i ltac:(lia)) as [Hrow _]. exact Hrow.
Qed.

Lemma rows_wf_valid : forall rows n i,
  rows_well_formed_28 rows n -> 0 <= i < n ->
  valid_string (row_payload_z_28 (Znth i rows nil)).
Proof.
  intros. destruct H as [_ H]. destruct (H i ltac:(lia)) as [_ [Hv _]]. exact Hv.
Qed.

Lemma rows_wf_ascii : forall rows n i,
  rows_well_formed_28 rows n -> 0 <= i < n ->
  all_ascii (row_payload_z_28 (Znth i rows nil)).
Proof.
  intros. destruct H as [_ H]. destruct (H i ltac:(lia)) as [_ [_ [Ha _]]]. exact Ha.
Qed.

Lemma rows_wf_len : forall rows n i,
  rows_well_formed_28 rows n -> 0 <= i < n ->
  string_length (row_payload_z_28 (Znth i rows nil)) < INT_MAX.
Proof.
  intros. destruct H as [_ H]. destruct (H i ltac:(lia)) as [_ [_ [_ Hl]]]. exact Hl.
Qed.

Lemma Zlength_c_string : forall s, Zlength (c_string s) = string_length s + 1.
Proof.
  intros. unfold c_string, string_length.
  rewrite Zlength_app. rewrite Zlength_cons, Zlength_nil. lia.
Qed.

(* ===== extra: default list, sublist splits, conversion, cstring split ===== *)

Lemma Znth_rows_default : forall (l : list (list Z)) i d,
  0 <= i < Zlength l -> Znth i l d = Znth i l nil.
Proof.
  intros. unfold Znth. apply nth_indep.
  rewrite Zlength_correct in H. lia.
Qed.

Lemma sublist0_app_exact : forall {A} (l m : list A),
  sublist 0 (Zlength l) (l ++ m) = l.
Proof.
  intros. unfold sublist. rewrite skipn_O.
  rewrite firstn_app.
  rewrite Zlength_correct. rewrite Nat2Z.id.
  rewrite firstn_all.
  replace (length l - length l)%nat with 0%nat by lia.
  simpl. rewrite app_nil_r. reflexivity.
Qed.

Lemma CharArray_full_cong : forall p n1 n2 (l1 l2 : list Z),
  n1 = n2 -> l1 = l2 ->
  CharArray.full p n1 l1 |-- CharArray.full p n2 l2.
Proof. intros. subst. entailer!. Qed.

Lemma cstring_full_split : forall p (s : list Z),
  CharArray.full p (string_length s + 1) (c_string s) |--
  CharArray.full p (string_length s) s **
  CharArray.full (p + string_length s * sizeof ( CHAR )) 1 (0 :: nil).
Proof.
  intros p s. unfold c_string, string_length.
  sep_apply (CharArray.full_split_to_full p (Zlength s) (Zlength s + 1) (s ++ 0 :: nil)
              ltac:(pose proof (Zlength_nonneg s); lia)).
  rewrite sublist0_app_exact.
  rewrite (helper_sublist_app_last_Z s 0).
  replace (Zlength s + 1 - Zlength s) with 1 by lia.
  cancel.
Qed.

Lemma CharArray_full_concat : forall p n m (l1 l2 : list Z),
  0 <= n -> m = Zlength l2 ->
  CharArray.full p n l1 ** CharArray.full (p + n * sizeof ( CHAR )) m l2
  |-- CharArray.full p (n + m) (l1 ++ l2).
Proof.
  intros p n m l1 l2 Hn Hm. subst m.
  pose proof (Zlength_nonneg l2).
  replace (Zlength l2) with (n + Zlength l2 - n) at 1 by lia.
  sep_apply (CharArray.full_merge_to_full p n (n + Zlength l2) l1 l2 ltac:(lia)).
  entailer!.
Qed.

(* ===================== witness proofs ===================== *)

Lemma proof_of_concatenate_safety_wit_8_split_goal_1 : concatenate_safety_wit_8_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_safety_wit_8_split_goal_2 : concatenate_safety_wit_8_split_goal_2.
Proof. Abort.
Lemma proof_of_concatenate_safety_wit_8 : concatenate_safety_wit_8.
Proof.
  pre_process.
  assert (Hb : concat_prefix_len_28 rows (i + 1) + 1 < INT_MAX).
  { match goal with H : forall p : Z, _ |- _ => apply (H (i + 1)); lia end. }
  pose proof (concat_prefix_len_nonneg rows (i + 1)).
  entailer!.
Qed.

Lemma proof_of_concatenate_safety_wit_11_split_goal_1 : concatenate_safety_wit_11_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_safety_wit_11_split_goal_2 : concatenate_safety_wit_11_split_goal_2.
Proof. Abort.
Lemma proof_of_concatenate_safety_wit_11 : concatenate_safety_wit_11.
Proof.
  pre_process.
  assert (Hb : concat_prefix_len_28 rows (i + 1) + 1 < INT_MAX).
  { match goal with H : forall p : Z, _ |- _ => apply (H (i + 1)); lia end. }
  pose proof (concat_prefix_len_nonneg rows (i + 1)).
  entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_1_split_goal_1 : concatenate_entail_wit_1_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_1 : concatenate_entail_wit_1.
Proof.
  pre_process.
  all: pose proof (concat_prefix_len_0 rows).
  all: entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_2_split_goal_spatial : concatenate_entail_wit_2_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_2 : concatenate_entail_wit_2.
Proof.
  left. pre_process_default.
  sep_apply (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows); [ Intros rp | lia ].
  Exists rp.
  unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full rp (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full rp (Zlength (Znth i rows nil)) (Znth i rows nil)).
  entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_3_split_goal_1 : concatenate_entail_wit_3_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_3_split_goal_2 : concatenate_entail_wit_3_split_goal_2.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_3_split_goal_spatial : concatenate_entail_wit_3_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_3 : concatenate_entail_wit_3.
Proof.
  aggressive_pre_process.
  assert (Hrow : Znth i rows nil = c_string (row_payload_z_28 (Znth i rows nil)))
    by (apply (rows_wf_row rows strings_size_pre i); [ assumption | lia ]).
  assert (Hlen : Zlength (Znth i rows nil) = string_length (row_payload_z_28 (Znth i rows nil)) + 1)
    by (rewrite Hrow at 1; apply Zlength_c_string).
  pose proof (rows_wf_valid rows strings_size_pre i ltac:(assumption) ltac:(lia)).
  pose proof (rows_wf_len rows strings_size_pre i ltac:(assumption) ltac:(lia)).
  entailer!.
  apply CharArray_full_cong; assumption.
Qed.

Lemma proof_of_concatenate_entail_wit_4_split_goal_1 : concatenate_entail_wit_4_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_4_split_goal_spatial : concatenate_entail_wit_4_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_4 : concatenate_entail_wit_4.
Proof.
  aggressive_pre_process.
  assert (Hrow : Znth i rows nil = c_string (row_payload_z_28 (Znth i rows nil)))
    by (apply (rows_wf_row rows strings_size_pre i); [ assumption | lia ]).
  assert (Hlen : Zlength (Znth i rows nil) = string_length (row_payload_z_28 (Znth i rows nil)) + 1)
    by (rewrite Hrow at 1; apply Zlength_c_string).
  assert (Hstep : concat_prefix_len_28 rows (i + 1) - concat_prefix_len_28 rows i
                  = string_length (row_payload_z_28 (Znth i rows nil))).
  { rewrite (concat_prefix_len_step rows i).
    - unfold string_length. lia.
    - pose proof (rows_wf_Zlength rows strings_size_pre ltac:(assumption)). lia. }
  entailer!.
  apply CharArray_full_cong; [ symmetry; assumption | symmetry; assumption ].
Qed.

Lemma proof_of_concatenate_entail_wit_5_split_goal_spatial : concatenate_entail_wit_5_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_5 : concatenate_entail_wit_5.
Proof.
  aggressive_pre_process.
  pose proof (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_6_split_goal_1 : concatenate_entail_wit_6_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_6_split_goal_2 : concatenate_entail_wit_6_split_goal_2.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_6_split_goal_3 : concatenate_entail_wit_6_split_goal_3.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_6_split_goal_spatial : concatenate_entail_wit_6_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_6 : concatenate_entail_wit_6.
Proof.
  aggressive_pre_process.
  assert (i = strings_size_pre) by lia. subst i.
  rewrite concat_prefix_payload_0. rewrite concat_prefix_len_0.
  entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_7_split_goal_spatial : concatenate_entail_wit_7_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_7 : concatenate_entail_wit_7.
Proof.
  aggressive_pre_process.
  rewrite (Znth_rows_default rows i __default__List_Z).
  - entailer!.
  - pose proof (rows_wf_Zlength rows strings_size_pre ltac:(assumption)). lia.
Qed.

Lemma proof_of_concatenate_entail_wit_8_split_goal_1 : concatenate_entail_wit_8_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_8_split_goal_2 : concatenate_entail_wit_8_split_goal_2.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_8_split_goal_spatial : concatenate_entail_wit_8_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_8 : concatenate_entail_wit_8.
Proof.
  aggressive_pre_process.
  assert (Hrow : Znth i rows nil = c_string (row_payload_z_28 (Znth i rows nil)))
    by (apply (rows_wf_row rows strings_size_pre i); [ assumption | lia ]).
  assert (Hlen : Zlength (Znth i rows nil) = string_length (row_payload_z_28 (Znth i rows nil)) + 1)
    by (rewrite Hrow at 1; apply Zlength_c_string).
  pose proof (rows_wf_valid rows strings_size_pre i ltac:(assumption) ltac:(lia)).
  pose proof (rows_wf_len rows strings_size_pre i ltac:(assumption) ltac:(lia)).
  entailer!.
  apply CharArray_full_cong; assumption.
Qed.

Lemma proof_of_concatenate_entail_wit_9_split_goal_1 : concatenate_entail_wit_9_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_9_split_goal_2 : concatenate_entail_wit_9_split_goal_2.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_9_split_goal_3 : concatenate_entail_wit_9_split_goal_3.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_9_split_goal_4 : concatenate_entail_wit_9_split_goal_4.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_9_split_goal_spatial : concatenate_entail_wit_9_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_9 : concatenate_entail_wit_9.
Proof.
  aggressive_pre_process.
  subst retval.
  pose proof (rows_wf_Zlength rows strings_size_pre ltac:(assumption)) as HZ.
  assert (Hstep : concat_prefix_len_28 rows (i + 1)
                  = concat_prefix_len_28 rows i + Zlength (row_payload_z_28 (Znth i rows nil)))
    by (apply concat_prefix_len_step; lia).
  assert (Hmono : concat_prefix_len_28 rows (i + 1) <= concat_prefix_len_28 rows strings_size_pre)
    by (apply concat_prefix_len_mono; lia).
  pose proof (Zlength_nonneg (row_payload_z_28 (Znth i rows nil))) as Hnn.
  pose proof (rows_wf_ascii rows strings_size_pre i ltac:(assumption) ltac:(lia)).
  assert (Hsl : string_length (row_payload_z_28 (Znth i rows nil))
                = Zlength (row_payload_z_28 (Znth i rows nil))) by reflexivity.
  sep_apply (cstring_full_split row_ptr (row_payload_z_28 (Znth i rows nil))).
  sep_apply (CharArray.undef_seg_split_to_undef_seg out k
              (k + string_length (row_payload_z_28 (Znth i rows nil))) total ltac:(lia)).
  sep_apply (CharArray.undef_seg_to_undef_full out k
              (k + string_length (row_payload_z_28 (Znth i rows nil)))).
  replace (k + string_length (row_payload_z_28 (Znth i rows nil)) - k)
    with (string_length (row_payload_z_28 (Znth i rows nil))) by lia.
  entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_10_split_goal_1 : concatenate_entail_wit_10_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_10_split_goal_spatial : concatenate_entail_wit_10_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_10 : concatenate_entail_wit_10.
Proof.
  aggressive_pre_process.
  subst out_prefix_2.
  pose proof (rows_wf_Zlength rows strings_size_pre ltac:(assumption)) as HZ.
  assert (Hrow : Znth i rows nil = c_string (row_payload_z_28 (Znth i rows nil)))
    by (apply (rows_wf_row rows strings_size_pre i); [ assumption | lia ]).
  assert (Hpstep : concat_prefix_payload_28 rows (i + 1)
                   = concat_prefix_payload_28 rows i ++ row_payload_z_28 (Znth i rows nil))
    by (apply concat_prefix_payload_step; lia).
  assert (Hstep : concat_prefix_len_28 rows (i + 1)
                  = concat_prefix_len_28 rows i + Zlength (row_payload_z_28 (Znth i rows nil)))
    by (apply concat_prefix_len_step; lia).
  assert (HlenR : Zlength (Znth i rows nil) = len + 1).
  { rewrite Hrow. rewrite Zlength_c_string. lia. }
  assert (Hcontent : row_payload_z_28 (Znth i rows nil) ++ 0 :: nil = Znth i rows nil).
  { pose proof Hrow as H'. unfold c_string in H'. symmetry. exact H'. }
  pose proof (Zlength_nonneg (row_payload_z_28 (Znth i rows nil))) as Hnn.
  (* merge the source string back to full(row_ptr, len+1, payload++[0]) *)
  sep_apply (CharArray_full_concat row_ptr len 1
              (row_payload_z_28 (Znth i rows nil)) (0 :: nil) ltac:(lia) ltac:(reflexivity)).
  (* convert to full(row_ptr, Zlength rows[i], rows[i]) *)
  sep_apply (CharArray_full_cong row_ptr (len + 1) (Zlength (Znth i rows nil))
              (row_payload_z_28 (Znth i rows nil) ++ 0 :: nil) (Znth i rows nil)
              (eq_sym HlenR) Hcontent).
  (* close CharPtrArray2 *)
  pose proof (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  (* merge the output buffer *)
  sep_apply (CharArray_full_concat out k len
              (concat_prefix_payload_28 rows i) (row_payload_z_28 (Znth i rows nil)) ltac:(lia) ltac:(lia)).
  rewrite <- Hpstep.
  entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_12_split_goal_1 : concatenate_entail_wit_12_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_12_split_goal_2 : concatenate_entail_wit_12_split_goal_2.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_12_split_goal_3 : concatenate_entail_wit_12_split_goal_3.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_12_split_goal_spatial : concatenate_entail_wit_12_split_goal_spatial.
Proof. Abort.
Lemma proof_of_concatenate_entail_wit_12 : concatenate_entail_wit_12.
Proof.
  aggressive_pre_process.
  assert (i = strings_size_pre) by lia. subst i.
  assert (HZ : strings_size_pre = Zlength rows)
    by (symmetry; apply (rows_wf_Zlength rows strings_size_pre); assumption).
  assert (Hspec : problem_28_spec_z rows (concat_prefix_payload_28 rows strings_size_pre)).
  { rewrite HZ. rewrite concat_prefix_payload_full. apply problem_28_spec_z_final. }
  replace total with (k + 1) by lia.
  entailer!.
Qed.

Lemma proof_of_concatenate_return_wit_1 : concatenate_return_wit_1.
Proof.
  aggressive_pre_process.
  Exists (concat_prefix_payload_28 rows strings_size_pre).
  assert (Hk : k = Zlength (concat_prefix_payload_28 rows strings_size_pre)).
  { unfold concat_prefix_len_28 in *. lia. }
  rewrite Hk.
  entailer!.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_2_pure_split_goal_1 : concatenate_partial_solve_wit_2_pure_split_goal_1.
Proof. Abort.
Lemma proof_of_concatenate_partial_solve_wit_2_pure_split_goal_2 : concatenate_partial_solve_wit_2_pure_split_goal_2.
Proof. Abort.
Lemma proof_of_concatenate_partial_solve_wit_2_pure : concatenate_partial_solve_wit_2_pure.
Proof.
  pre_process.
  assert (Hb : concat_prefix_len_28 rows i + 1 < INT_MAX).
  { match goal with H : forall p : Z, _ |- _ => apply (H i); lia end. }
  pose proof (concat_prefix_len_nonneg rows i).
  entailer!.
Qed.
