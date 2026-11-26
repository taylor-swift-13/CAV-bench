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
From SimpleC.EE.CAV.verify_20260711_19073578_p074_total_match Require Import p074_total_match_goal.
From SimpleC.EE.CAV.verify_20260711_19073578_p074_total_match Require Import p074_total_match_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Local Open Scope sac.
Local Open Scope list_scope.

(* ================================================================= *)
(*  Mathematical helper lemmas about the prefix-sum specification     *)
(*  and the CharArray / store_string bridge.                          *)
(* ================================================================= *)

Lemma firstn_S_snoc : forall {A} (d:A) (l:list A) (n:nat),
  (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil.
Proof.
  intros A d l; induction l as [|a l IH]; intros n Hn; simpl in Hn; [lia|].
  destruct n as [|n']; simpl.
  - reflexivity.
  - f_equal. apply IH. lia.
Qed.

Lemma rows_total_len_nonneg : forall l, 0 <= rows_total_len_z_74 l.
Proof.
  induction l as [|r rest IH]; simpl.
  - lia.
  - unfold row_len_z_74. pose proof (string_length_nonneg (row_payload_z_74 r)). lia.
Qed.

Lemma rows_total_len_app : forall l1 l2,
  rows_total_len_z_74 (l1 ++ l2) = rows_total_len_z_74 l1 + rows_total_len_z_74 l2.
Proof.
  induction l1 as [|r rest IH]; intros; simpl.
  - lia.
  - rewrite IH. lia.
Qed.

Lemma total_prefix_zero : forall rows, total_prefix_len_z_74 rows 0 = 0.
Proof. intros. unfold total_prefix_len_z_74. reflexivity. Qed.

Lemma total_prefix_step : forall rows k,
  0 <= k < Zlength rows ->
  total_prefix_len_z_74 rows (k + 1) =
  total_prefix_len_z_74 rows k + row_len_z_74 (Znth k rows nil).
Proof.
  intros rows k Hk.
  unfold total_prefix_len_z_74.
  assert (Hlen : (Z.to_nat k < length rows)%nat).
  { rewrite Zlength_correct in Hk. lia. }
  replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
  rewrite (firstn_S_snoc nil rows (Z.to_nat k) Hlen).
  rewrite rows_total_len_app.
  simpl. unfold Znth. lia.
Qed.

Lemma total_prefix_full : forall rows,
  total_prefix_len_z_74 rows (Zlength rows) = rows_total_len_z_74 rows.
Proof.
  intros rows. unfold total_prefix_len_z_74.
  rewrite firstn_all2.
  - reflexivity.
  - rewrite Zlength_correct. lia.
Qed.

Lemma total_prefix_bound : forall rows k,
  0 <= k -> total_prefix_len_z_74 rows k <= rows_total_len_z_74 rows.
Proof.
  intros rows k Hk. unfold total_prefix_len_z_74.
  rewrite <- (firstn_skipn (Z.to_nat k) rows) at 2.
  rewrite rows_total_len_app.
  pose proof (rows_total_len_nonneg (skipn (Z.to_nat k) rows)). lia.
Qed.

Lemma total_prefix_nonneg : forall rows k,
  0 <= total_prefix_len_z_74 rows k.
Proof.
  intros. unfold total_prefix_len_z_74. apply rows_total_len_nonneg.
Qed.

Lemma c_string_Zlength : forall s, Zlength (c_string s) = string_length s + 1.
Proof.
  intros. unfold c_string, string_length. rewrite Zlength_app.
  rewrite Zlength_cons, Zlength_nil. lia.
Qed.

Lemma string_of_list_z_length : forall l,
  String.length (string_of_list_z_74 l) = length l.
Proof.
  induction l as [|c rest IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma row_len_eq_of_nat : forall r,
  row_len_z_74 r = Z.of_nat (String.length (row_string_z_74 r)).
Proof.
  intros r. unfold row_len_z_74, row_string_z_74, string_length.
  rewrite string_of_list_z_length.
  rewrite Zlength_correct. reflexivity.
Qed.

Lemma rows_total_len_eq_sum_acc : forall rows a,
  Z.of_nat a + rows_total_len_z_74 rows =
  Z.of_nat (fold_left (fun acc s => (acc + String.length s)%nat)
                      (rows_to_strings_z_74 rows) a).
Proof.
  induction rows as [|r rest IH]; intros a.
  - simpl. lia.
  - unfold rows_to_strings_z_74 in *.
    cbn [rows_total_len_z_74 map fold_left].
    rewrite <- IH.
    rewrite Nat2Z.inj_add.
    rewrite <- row_len_eq_of_nat.
    lia.
Qed.

Lemma rows_total_len_eq_sum : forall rows,
  rows_total_len_z_74 rows =
  Z.of_nat (fold_left (fun acc s => (acc + String.length s)%nat)
                      (rows_to_strings_z_74 rows) 0%nat).
Proof.
  intros rows. pose proof (rows_total_len_eq_sum_acc rows 0%nat) as H.
  simpl in H. lia.
Qed.

Lemma charfull_to_store_string : forall row_ptr row payload,
  row = c_string payload ->
  CharArray.full row_ptr (Zlength row) row |-- store_string row_ptr payload.
Proof.
  intros. subst row. unfold store_string. rewrite c_string_Zlength.
  entailer!.
Qed.

Lemma store_string_to_charfull : forall row_ptr row payload,
  row = c_string payload ->
  store_string row_ptr payload |-- CharArray.full row_ptr (Zlength row) row.
Proof.
  intros. subst row. unfold store_string. rewrite c_string_Zlength.
  entailer!.
Qed.

Lemma wf_at : forall rows n i, rows_well_formed_74 rows n -> 0 <= i < n ->
  Znth i rows nil = c_string (row_payload_z_74 (Znth i rows nil)) /\
  valid_string (row_payload_z_74 (Znth i rows nil)) /\
  string_length (row_payload_z_74 (Znth i rows nil)) < INT_MAX.
Proof.
  intros rows n i Hwf Hi. destruct Hwf as (_ & _ & _ & H). exact (H i Hi).
Qed.

Lemma wf_Zlength : forall rows n, rows_well_formed_74 rows n -> Zlength rows = n.
Proof. intros rows n Hwf. destruct Hwf as (H & _). exact H. Qed.

Lemma wf_total : forall rows n,
  rows_well_formed_74 rows n -> 0 <= rows_total_len_z_74 rows <= INT_MAX.
Proof. intros rows n Hwf. destruct Hwf as (_ & _ & H & _). exact H. Qed.

(* ================================================================= *)
(*  Witness proofs                                                    *)
(* ================================================================= *)

Lemma proof_of_total_match_safety_wit_6_split_goal_1 : total_match_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_safety_wit_6_split_goal_2 : total_match_safety_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  left. pre_process_default.
  destruct PreH12 as [Hi_range Hnum1].
  pose proof (wf_Zlength _ _ PreH10) as Hzl.
  pose proof (wf_total rows1 lst1_size_pre PreH10) as Htot.
  pose proof (total_prefix_step rows1 i ltac:(lia)) as Hstep.
  pose proof (total_prefix_bound rows1 (i+1) ltac:(lia)) as Hbound.
  pose proof (total_prefix_nonneg rows1 i) as Hnn.
  pose proof (string_length_nonneg (row_payload_z_74 (Znth i rows1 nil))) as Hsl.
  unfold row_len_z_74 in Hstep.
  entailer!; lia.
Qed.

Lemma proof_of_total_match_safety_wit_9_split_goal_1 : total_match_safety_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_safety_wit_9_split_goal_2 : total_match_safety_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  left. pre_process_default.
  destruct PreH12 as [Hi_range Hnum2].
  pose proof (wf_Zlength _ _ PreH11) as Hzl.
  pose proof (wf_total rows2 lst2_size_pre PreH11) as Htot.
  pose proof (total_prefix_step rows2 i ltac:(lia)) as Hstep.
  pose proof (total_prefix_bound rows2 (i+1) ltac:(lia)) as Hbound.
  pose proof (total_prefix_nonneg rows2 i) as Hnn.
  pose proof (string_length_nonneg (row_payload_z_74 (Znth i rows2 nil))) as Hsl.
  unfold row_len_z_74 in Hstep.
  entailer!; lia.
Qed.

Lemma proof_of_total_match_entail_wit_1_split_goal_1 : total_match_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  left. pre_process_default.
  pose proof (Zlength_nonneg rows1) as Hnn.
  entailer!.
  unfold total_prefix_state_74. split.
  - lia.
  - rewrite total_prefix_zero. reflexivity.
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_1 : total_match_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_2_split_goal_2 : total_match_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_2_split_goal_3 : total_match_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_2_split_goal_spatial : total_match_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof.
  left. pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst1_pre i lst1_size_pre rows1).
  - dump_pre_spatial; lia.
  - Intros row_ptr. Exists row_ptr.
    unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)).
    destruct (wf_at rows1 lst1_size_pre i PreH8 ltac:(lia)) as [Heq [Hvalid Hlt]].
    sep_apply (charfull_to_store_string row_ptr (Znth i rows1 nil)
                 (row_payload_z_74 (Znth i rows1 nil)) Heq).
    entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_3_split_goal_1 : total_match_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3_split_goal_spatial : total_match_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof.
  left. pre_process_default.
  destruct (wf_at rows1 lst1_size_pre i PreH10 ltac:(lia)) as [Heq [Hvalid Hlt]].
  sep_apply (store_string_to_charfull row_ptr (Znth i rows1 nil)
               (row_payload_z_74 (Znth i rows1 nil)) Heq).
  pose proof (CharPtrArray2.missing_i_merge_to_full lst1_pre i lst1_size_pre row_ptr rows1
                (Znth i rows1 nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  destruct PreH12 as [Hi_range Hnum1].
  pose proof (wf_Zlength _ _ PreH10) as Hzl.
  entailer!.
  unfold total_prefix_state_74. split.
  - lia.
  - rewrite total_prefix_step by lia. unfold row_len_z_74. lia.
Qed.

Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof.
  left. pre_process_default.
  subst num2.
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_5_split_goal_1 : total_match_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5_split_goal_2 : total_match_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  left. pre_process_default.
  destruct PreH10 as [Hi_range Hnum1].
  pose proof (wf_Zlength _ _ PreH8) as Hzl.
  pose proof (Zlength_nonneg rows2) as Hnn2.
  assert (Hieq : i = Zlength rows1) by lia.
  entailer!.
  all: try (rewrite Hnum1, Hieq; apply total_prefix_full).
  all: try (unfold total_prefix_state_74; split;
            [ lia | first [ assumption | rewrite total_prefix_zero; reflexivity ] ]).
Qed.

Lemma proof_of_total_match_entail_wit_6_split_goal_1 : total_match_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_6_split_goal_2 : total_match_entail_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_6_split_goal_3 : total_match_entail_wit_6_split_goal_3.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_6_split_goal_spatial : total_match_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Proof.
  left. pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst2_pre i lst2_size_pre rows2).
  - dump_pre_spatial; lia.
  - Intros row_ptr. Exists row_ptr.
    unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)).
    destruct (wf_at rows2 lst2_size_pre i PreH9 ltac:(lia)) as [Heq [Hvalid Hlt]].
    sep_apply (charfull_to_store_string row_ptr (Znth i rows2 nil)
                 (row_payload_z_74 (Znth i rows2 nil)) Heq).
    entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_7_split_goal_1 : total_match_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_7_split_goal_spatial : total_match_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof.
  left. pre_process_default.
  destruct (wf_at rows2 lst2_size_pre i PreH11 ltac:(lia)) as [Heq [Hvalid Hlt]].
  sep_apply (store_string_to_charfull row_ptr (Znth i rows2 nil)
               (row_payload_z_74 (Znth i rows2 nil)) Heq).
  pose proof (CharPtrArray2.missing_i_merge_to_full lst2_pre i lst2_size_pre row_ptr rows2
                (Znth i rows2 nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  destruct PreH12 as [Hi_range Hnum2].
  pose proof (wf_Zlength _ _ PreH11) as Hzl.
  entailer!.
  unfold total_prefix_state_74. split.
  - lia.
  - rewrite total_prefix_step by lia. unfold row_len_z_74. lia.
Qed.

Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof.
  left. pre_process_default.
  Exists num1_2 lst1_size_pre.
  pose proof (wf_Zlength _ _ PreH8) as Hzl.
  pose proof (Zlength_nonneg rows1) as Hnn.
  entailer!.
  unfold total_prefix_state_74. split.
  - lia.
  - rewrite PreH1, <- Hzl. symmetry. apply total_prefix_full.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  pre_process_default.
  assert (Hnum2 : num2 = rows_total_len_z_74 rows2).
  { destruct PreH13 as [Hr2 Hn2].
    pose proof (wf_Zlength _ _ PreH11) as Hzl2.
    assert (Hi2 : i_2 = Zlength rows2) by lia.
    rewrite Hi2 in Hn2. rewrite Hn2. apply total_prefix_full. }
  Left.
  Exists lst1_pre rows1 lst1_size_pre.
  entailer!.
  unfold problem_74_spec_z, problem_74_spec. cbv zeta.
  left. split; [ | reflexivity ].
  pose proof (rows_total_len_eq_sum rows1) as Hs1.
  pose proof (rows_total_len_eq_sum rows2) as Hs2.
  lia.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  pre_process_default.
  assert (Hnum2 : num2 = rows_total_len_z_74 rows2).
  { destruct PreH13 as [Hr2 Hn2].
    pose proof (wf_Zlength _ _ PreH11) as Hzl2.
    assert (Hi2 : i_2 = Zlength rows2) by lia.
    rewrite Hi2 in Hn2. rewrite Hn2. apply total_prefix_full. }
  Right.
  Exists lst2_pre rows2 lst2_size_pre.
  entailer!.
  unfold problem_74_spec_z, problem_74_spec. cbv zeta.
  right. split; [ | reflexivity ].
  pose proof (rows_total_len_eq_sum rows1) as Hs1.
  pose proof (rows_total_len_eq_sum rows2) as Hs2.
  lia.
Qed.
