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
From SimpleC.EE.CAV.verify_20260707_01555217806_p028_concatenate Require Import p028_concatenate_goal.
From SimpleC.EE.CAV.verify_20260707_01555217806_p028_concatenate Require Import p028_concatenate_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p028_concatenate.
Local Open Scope sac.

(* Helper lemma: string_of_list_z_28 distributes over app *)
Lemma string_of_list_z_28_app : forall l1 l2,
  string_of_list_z_28 (l1 ++ l2) = String.append (string_of_list_z_28 l1) (string_of_list_z_28 l2).
Proof.
  induction l1; intros; simpl.
  - reflexivity.
  - rewrite IHl1. reflexivity.
Qed.

(* Helper: String.append s EmptyString = s *)
Lemma string_append_empty_r : forall s, String.append s EmptyString = s.
Proof.
  induction s; simpl.
  - reflexivity.
  - rewrite IHs. reflexivity.
Qed.

(* Helper lemma: String.concat "" over map row_string_z_28 equals string_of_list_z_28 of concat *)
Lemma concat_strings_eq_28 : forall rows,
  String.concat "" (map row_string_z_28 rows) = string_of_list_z_28 (concat_rows_payload_28 rows).
Proof.
  induction rows.
  - reflexivity.
  - replace (map row_string_z_28 (a :: rows)) with (row_string_z_28 a :: map row_string_z_28 rows) by reflexivity.
    replace (concat_rows_payload_28 (a :: rows)) with (row_payload_z_28 a ++ concat_rows_payload_28 rows) by reflexivity.
    rewrite string_of_list_z_28_app.
    rewrite <- IHrows.
    unfold row_string_z_28.
    destruct rows.
    + simpl. rewrite string_append_empty_r. reflexivity.
    + simpl. reflexivity.
Qed.

(* Helper: rows_well_formed gives row = c_string payload *)
Lemma rwf_28_row_cstring : forall rows n i,
  rows_well_formed_28 rows n -> 0 <= i < n ->
  Znth i rows nil = c_string (row_payload_z_28 (Znth i rows nil)).
Proof.
  intros rows n i Hrwf Hi.
  unfold rows_well_formed_28 in Hrwf.
  destruct Hrwf as [Hlen Hforall].
  specialize (Hforall i Hi).
  destruct Hforall as [Hrow _].
  exact Hrow.
Qed.

(* Helper: 0 < Zlength(row) when row = c_string(payload) *)
Lemma rwf_28_row_pos : forall rows n i,
  rows_well_formed_28 rows n -> 0 <= i < n ->
  0 < Zlength (Znth i rows nil).
Proof.
  intros rows n i Hrwf Hi.
  pose proof (rwf_28_row_cstring rows n i Hrwf Hi) as Hrow.
  rewrite Hrow.
  unfold c_string.
  rewrite Zlength_app.
  rewrite Zlength_cons, Zlength_nil.
  pose proof (Zlength_nonneg (row_payload_z_28 (Znth i rows nil))).
  lia.
Qed.

(* Helper: concat_prefix_payload_28(rows, 0) = nil *)
Lemma cpp_28_zero : forall rows, concat_prefix_payload_28 rows 0 = @nil Z.
Proof.
  intros. unfold concat_prefix_payload_28, concat_rows_payload_28.
  rewrite Z2Nat.inj_0. simpl. reflexivity.
Qed.

(* Helper: concat_prefix_len_28(rows, 0) = 0 *)
Lemma cpl_28_zero : forall rows, concat_prefix_len_28 rows 0 = 0.
Proof.
  intros. unfold concat_prefix_len_28. rewrite cpp_28_zero. rewrite Zlength_nil. reflexivity.
Qed.

(* Helper: firstn (S n) l = firstn n l ++ nth n l d :: nil when n < length l *)
Lemma firstn_succ : forall (A: Type) (l: list A) (n: nat) (d: A),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l d :: nil).
Proof.
  induction l; intros n d H.
  - inversion H.
  - simpl in H. destruct n.
    + simpl. reflexivity.
    + simpl in *. rewrite (IHl n d) by lia. reflexivity.
Qed.

(* Helper: concat_rows_payload_28 distributes over app *)
Lemma concat_rows_payload_28_app : forall l1 l2,
  concat_rows_payload_28 (l1 ++ l2) = concat_rows_payload_28 l1 ++ concat_rows_payload_28 l2.
Proof.
  induction l1; intros; simpl.
  - reflexivity.
  - rewrite IHl1. rewrite app_assoc. reflexivity.
Qed.

(* Helper: app(concat_prefix_payload_28(rows, i), row_payload_z_28(Znth(i, rows, nil))) = concat_prefix_payload_28(rows, i+1) *)
Lemma cpp_28_step : forall rows i,
  0 <= i -> i < Zlength rows ->
  app (concat_prefix_payload_28 rows i) (row_payload_z_28 (Znth i rows (@nil Z)))
  = concat_prefix_payload_28 rows (i + 1).
Proof.
  intros rows i Hi0 Hi1.
  unfold concat_prefix_payload_28.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
  - replace (firstn (S (Z.to_nat i)) rows)
      with (firstn (Z.to_nat i) rows ++ (nth (Z.to_nat i) rows (@nil Z) :: nil)).
    + rewrite concat_rows_payload_28_app.
      simpl.
      rewrite app_nil_r.
      reflexivity.
    + symmetry. apply firstn_succ.
      pose proof (Z2Nat.id i Hi0) as Hid.
      rewrite Zlength_correct in Hi1.
      lia.
  - rewrite Z2Nat.inj_add by lia. replace (Z.to_nat 1) with 1%nat by reflexivity. rewrite Nat.add_1_r. reflexivity.
Qed.

(* Helper: concat_prefix_payload_28(rows, n) = concat_rows_payload_28(rows) when Zlength(rows) = n *)
Lemma cpp_28_full : forall rows n,
  Zlength rows = n -> concat_prefix_payload_28 rows n = concat_rows_payload_28 rows.
Proof.
  intros rows n Hlen.
  unfold concat_prefix_payload_28.
  subst n.
  assert (Heq : Z.to_nat (Zlength rows) = Datatypes.length rows).
  { pose proof (Zlength_correct rows) as Hc. rewrite Hc.
    exact (Nat2Z.id (Datatypes.length rows)). }
  rewrite Heq. apply f_equal. apply firstn_all2. lia.
Qed.


(* Helper: row_len_z_28 is non-negative *)
Lemma row_len_z_28_nonneg : forall row, 0 <= row_len_z_28 row.
Proof.
  intros. unfold row_len_z_28, string_length. apply Zlength_nonneg.
Qed.

(* Helper: concat_prefix_len_28 step *)
Lemma cpl_28_step : forall rows i,
  0 <= i -> i < Zlength rows ->
  concat_prefix_len_28 rows (i + 1) = concat_prefix_len_28 rows i + row_len_z_28 (Znth i rows (@nil Z)).
Proof.
  intros rows i Hi0 Hi1.
  unfold concat_prefix_len_28.
  rewrite <- (cpp_28_step rows i Hi0 Hi1).
  rewrite Zlength_app.
  unfold row_len_z_28, string_length.
  reflexivity.
Qed.

Lemma proof_of_concatenate_safety_wit_8_split_goal_1 : concatenate_safety_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_safety_wit_8_split_goal_2 : concatenate_safety_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_safety_wit_8 : concatenate_safety_wit_8.
Proof.
left. pre_process_default; try entailer!.
  all: try (specialize (PreH6 (i + 1) ltac:(repeat split; lia)); lia); try lia.
Qed.

Lemma proof_of_concatenate_entail_wit_1_split_goal_1 : concatenate_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_1 : concatenate_entail_wit_1.
Proof.
left. pre_process_default; try entailer!.
  all: try assumption; try lia; try (rewrite cpl_28_zero; reflexivity).
Qed.

Lemma proof_of_concatenate_entail_wit_2_split_goal_spatial : concatenate_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_2 : concatenate_entail_wit_2.
Proof.
left. pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - pre_process_default; lia.
  - Intros row_ptr. Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows (@nil Z))) (Znth i rows (@nil Z))) with
      (CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
        (Znth i rows (@nil Z))).
    entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_4_split_goal_1 : concatenate_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_4_split_goal_2 : concatenate_entail_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_4 : concatenate_entail_wit_4.
Proof.
right. intros.
  pose proof (row_len_z_28_nonneg (Znth i rows (@nil Z))) as Hrl.
  unfold rows_well_formed_28 in PreH6. destruct PreH6 as [Hlen _].
  pose proof (cpl_28_step rows i PreH2 ltac:(rewrite Hlen; exact PreH3)) as Hcpl.
  pre_process_default; try entailer!.
  all: lia.
Qed.

Lemma proof_of_concatenate_entail_wit_5_split_goal_1 : concatenate_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_5_split_goal_spatial : concatenate_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_5 : concatenate_entail_wit_5.
Proof.
right. pre_process_default; try entailer!.
  all: try assumption; try lia.
Qed.

Lemma proof_of_concatenate_entail_wit_6_split_goal_1 : concatenate_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_6_split_goal_2 : concatenate_entail_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_6_split_goal_3 : concatenate_entail_wit_6_split_goal_3.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_6 : concatenate_entail_wit_6.
Proof.
left. pre_process_default; try entailer!.
  all: try (assert (i = strings_size_pre) by lia; subst i;
    specialize (PreH7 strings_size_pre ltac:(repeat split; lia)); lia);
    try assumption; try lia.
Qed.

Lemma proof_of_concatenate_entail_wit_8_split_goal_1 : concatenate_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8_split_goal_2 : concatenate_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8_split_goal_spatial : concatenate_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8 : concatenate_entail_wit_8.
Proof.
left. pre_process_default; try entailer!.
  all: try assumption; try lia;
    try (rewrite cpl_28_zero; reflexivity);
    try (apply cpp_28_zero).
Qed.

Lemma proof_of_concatenate_entail_wit_9_split_goal_spatial : concatenate_entail_wit_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_9 : concatenate_entail_wit_9.
Proof.
left. pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - pre_process_default; lia.
  - Intros row_ptr. Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows (@nil Z))) (Znth i rows (@nil Z))) with
      (CharArray.full row_ptr (Zlength (Znth i rows (@nil Z)))
        (Znth i rows (@nil Z))).
    entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_11_split_goal_1 : concatenate_entail_wit_11_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_11_split_goal_2 : concatenate_entail_wit_11_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_11 : concatenate_entail_wit_11.
Proof.
right. intros.
  pose proof (row_len_z_28_nonneg (Znth i rows (@nil Z))) as Hrl.
  unfold rows_well_formed_28 in PreH6. destruct PreH6 as [Hlen _].
  pose proof (cpl_28_step rows i PreH2 ltac:(rewrite Hlen; exact PreH3)) as Hcpl.
  pre_process_default; try entailer!.
  all: lia.
Qed.

Lemma proof_of_concatenate_entail_wit_12_split_goal_1 : concatenate_entail_wit_12_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_12_split_goal_2 : concatenate_entail_wit_12_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_12 : concatenate_entail_wit_12.
Proof.
right. intros.
  pose proof (row_len_z_28_nonneg (Znth i rows (@nil Z))) as Hrl.
  unfold rows_well_formed_28 in PreH6. destruct PreH6 as [Hlen _].
  pose proof (cpl_28_step rows i PreH2 ltac:(rewrite Hlen; exact PreH3)) as Hcpl.
  pre_process_default; try entailer!.
  all: lia.
Qed.

Lemma proof_of_concatenate_entail_wit_13_split_goal_1 : concatenate_entail_wit_13_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_13_split_goal_2 : concatenate_entail_wit_13_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_13_split_goal_spatial : concatenate_entail_wit_13_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_13 : concatenate_entail_wit_13.
Proof.
right. pre_process_default; try entailer!.
  all: try assumption; try lia.
Qed.

Lemma proof_of_concatenate_entail_wit_14_split_goal_1 : concatenate_entail_wit_14_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_14_split_goal_2 : concatenate_entail_wit_14_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_14_split_goal_3 : concatenate_entail_wit_14_split_goal_3.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_14 : concatenate_entail_wit_14.
Proof.
left. pre_process_default; try entailer!.
  all: try (assert (i = strings_size_pre) by lia; subst i;
    specialize (PreH7 strings_size_pre ltac:(repeat split; lia)); lia);
    try assumption; try lia.
Qed.

Lemma proof_of_concatenate_return_wit_1 : concatenate_return_wit_1.
Proof.
right. pre_process_default.
  Exists (concat_prefix_payload_28 rows strings_size_pre).
  split_pure_spatial.
  - unfold concat_prefix_len_28 in PreH10.
    rewrite <- PreH10.
    cancel (CharArray.full out (k + 1)
      (app (concat_prefix_payload_28 rows strings_size_pre) (cons 0 (@nil Z)))).
  - pre_process_default.
    unfold problem_28_spec_z, problem_28_spec.
    unfold rows_well_formed_28 in PreH4.
    destruct PreH4 as [Hlen _].
    rewrite cpp_28_full by exact Hlen.
    apply concat_strings_eq_28.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_1_pure_split_goal_1 : concatenate_partial_solve_wit_1_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_partial_solve_wit_1_pure : concatenate_partial_solve_wit_1_pure.
Proof.
right. pre_process_default; try entailer!.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_3_pure_split_goal_1 : concatenate_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_partial_solve_wit_3_pure : concatenate_partial_solve_wit_3_pure.
Proof.
right. pre_process_default; try entailer!.
Qed.

