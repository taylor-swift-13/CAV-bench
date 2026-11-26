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
From SimpleC.EE.CAV.verify_20260722_1110028485_p149_sorted_list_sum Require Import p149_sorted_list_sum_goal.
From SimpleC.EE.CAV.verify_20260722_1110028485_p149_sorted_list_sum Require Import p149_sorted_list_sum_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p149_sorted_list_sum.
Local Open Scope sac.

Lemma firstn_succ_nil : forall (A: Type) (d: A) (n: nat) (l: list A),
  (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil.
Proof.
  intros A d n l. revert n. induction l as [|a l' IH]; intros n H.
  - simpl in H. lia.
  - destruct n as [|n'].
    + simpl. reflexivity.
    + simpl in H. assert (H' : (n' < length l')%nat) by lia.
      specialize (IH n' H').
      change (firstn (S (S n')) (a :: l')) with (a :: firstn (S n') l').
      change (firstn (S n') (a :: l')) with (a :: firstn n' l').
      change (nth (S n') (a :: l') d) with (nth n' l' d).
      rewrite IH. simpl. reflexivity.
Qed.

Lemma filter_even_rows_app_149 : forall (l : list (@list Z)) (x : @list Z),
  filter_even_rows_149 (l ++ x :: nil) =
  filter_even_rows_149 l ++ (if even_row_z_149 x then x :: nil else (@nil (@list Z))).
Proof.
  intros l x. induction l as [|a l' IH].
  - simpl. reflexivity.
  - simpl. rewrite IH. destruct (even_row_z_149 a); simpl; reflexivity.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_1 : sorted_list_sum_entail_wit_1.
Proof.
  right. pre_process_default. Exists (@nil (@list Z)).
  assert (Hzl : 0 <= Zlength rows) by (destruct PreH5 as [Hl _]; lia).
  split_pures;
    try assumption; try lia; try reflexivity;
    try (unfold filter_even_state_149, filter_even_prefix_149, filter_even_rows_149;
         cbn; split; [lia | reflexivity]);
    try (rewrite Zlength_nil; reflexivity);
    try entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_2 : sorted_list_sum_entail_wit_2.
Proof.
  left. pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst_pre i lst_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr. Exists row_ptr. Exists output_ptrs_2. Exists output_rows_2.
    unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_3 : sorted_list_sum_entail_wit_3.
Proof.
  left. pre_process_default. Exists output_ptrs_2. Exists output_rows_2.
  destruct PreH3 as [Hzl [Hlt Hforall]].
  specialize (Hforall i ltac:(lia)). cbv beta in Hforall.
  destruct Hforall as [Hcs [Hvalid Hlenmax]].
  assert (Hlen : Zlength (Znth i rows nil) = string_length (row_payload_z_149 (Znth i rows nil)) + 1).
  { rewrite Hcs. unfold c_string, string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia. }
  rewrite <- Hlen, <- Hcs.
  entailer!.
  all: try assumption; try lia; try reflexivity; try (rewrite <- Hlen; assumption); try (rewrite <- Hcs; assumption).
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_4 : sorted_list_sum_entail_wit_4.
Proof.
  left. pre_process_default. Exists output_ptrs_2. Exists output_rows_2.
  rewrite <- PreH17, <- PreH18.
  entailer!.
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_5 : sorted_list_sum_entail_wit_5.
Proof.
  right. pre_process_default. Exists output_rows_2.
  destruct PreH4 as [Hzl [Hlt Hforall]].
  specialize (Hforall i ltac:(lia)). cbv beta in Hforall.
  destruct Hforall as [Hcs [Hvalid Hlenmax]].
  assert (Hlen : Zlength (Znth i rows nil) = string_length (row_payload_z_149 (Znth i rows nil)) + 1).
  { rewrite Hcs. unfold c_string, string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia. }
  assert (Heven : even_row_z_149 (Znth i rows nil) = true).
  { unfold even_row_z_149, row_len_z_149. rewrite <- PreH16.
    apply Z.even_spec. exists (len / 2). rewrite Z.div_mod by lia. rewrite PreH1. lia. }
  assert (Hfn : firstn (Z.to_nat (i + 1)) rows = firstn (Z.to_nat i) rows ++ Znth i rows nil :: nil).
  { replace (i + 1) with (Z.succ i) by lia. rewrite Z.to_nat_succ.
    unfold Znth. apply (firstn_succ_nil _ (@nil (@list Z))).
    destruct PreH4 as [Hzl2 _]. rewrite Zlength_correct in Hzl2.
    rewrite Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
  unfold filter_even_state_149 in PreH12. destruct PreH12 as [Hfs1 Hfs2].
  entailer!.
  - unfold filter_even_state_149, filter_even_prefix_149. rewrite Hfn.
    rewrite filter_even_rows_app_149. rewrite Heven. simpl. split; [lia | ].
    rewrite Hfs2. reflexivity.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. rewrite PreH13. lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. rewrite PreH14. lia.
  - assumption.
  - assumption.
  - assumption.
  - assumption.
  - lia.
  - assumption.
  - assumption.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_6 : sorted_list_sum_entail_wit_6.
Proof.
  right. pre_process_default. Exists output_rows_2.
  destruct PreH4 as [Hzl [Hlt Hforall]].
  specialize (Hforall i ltac:(lia)). cbv beta in Hforall.
  destruct Hforall as [Hcs [Hvalid Hlenmax]].
  assert (Hlen : Zlength (Znth i rows nil) = string_length (row_payload_z_149 (Znth i rows nil)) + 1).
  { rewrite Hcs. unfold c_string, string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia. }
  assert (Hodd : even_row_z_149 (Znth i rows nil) = false).
  { unfold even_row_z_149, row_len_z_149. rewrite <- PreH16.
    destruct (Z.even len) eqn:E.
    - exfalso. apply Z.even_spec in E. destruct E as [m Hm].
      rewrite Hm in PreH1. rewrite Z.mul_comm in PreH1.
      rewrite Z.mod_mul by lia in PreH1. simpl in PreH1. lia.
    - reflexivity. }
  assert (Hfn : firstn (Z.to_nat (i + 1)) rows = firstn (Z.to_nat i) rows ++ Znth i rows nil :: nil).
  { replace (i + 1) with (Z.succ i) by lia. rewrite Z.to_nat_succ.
    unfold Znth. apply (firstn_succ_nil _ (@nil (@list Z))).
    destruct PreH4 as [Hzl2 _]. rewrite Zlength_correct in Hzl2.
    rewrite Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
  unfold filter_even_state_149 in PreH12. destruct PreH12 as [Hfs1 Hfs2].
  entailer!.
  - unfold filter_even_state_149, filter_even_prefix_149. rewrite Hfn.
    rewrite filter_even_rows_app_149. rewrite Hodd. simpl. split; [lia | ].
    rewrite Hfs2. reflexivity.
  - assumption.
  - assumption.
  - assumption.
  - assumption.
  - lia.
  - assumption.
  - assumption.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_7_1 : sorted_list_sum_entail_wit_7_1.
Proof.
  left. pre_process_default. Exists (output_ptrs_2 ++ cur :: nil). Exists output_rows_next.
  pose proof (CharPtrArray2.missing_i_merge_to_full lst_pre i lst_size_pre cur rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr in Hmerge.
  change (CharPtrArray2.ElemArray.full cur (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full cur (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
  sep_apply_l_atomic (PtrArray.seg_single data output_size cur).
  - sep_apply (PtrArray.seg_merge_to_seg data 0 output_size (output_size + 1) output_ptrs_2 (cur :: nil)); try lia.
    entailer!.
  - entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_7_2 : sorted_list_sum_entail_wit_7_2.
Proof.
  left. pre_process_default. Exists output_ptrs_2. Exists output_rows_2.
  pose proof (CharPtrArray2.missing_i_merge_to_full lst_pre i lst_size_pre cur rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr in Hmerge.
  change (CharPtrArray2.ElemArray.full cur (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full cur (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_8 : sorted_list_sum_entail_wit_8.
Proof.
  left. pre_process_default. Exists output_ptrs_2. Exists output_rows_2.
  entailer!.
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_8_split_goal_1 : sorted_list_sum_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_sorted_list_sum_entail_wit_8_split_goal_2 : sorted_list_sum_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_sorted_list_sum_return_wit_1 : sorted_list_sum_return_wit_1.
Proof.
  left. pre_process_default.
  Exists sorted_ptrs. Exists sorted_rows. Exists output_size_2. Exists data_2.
  destruct PreH7 as [Hzl _].
  assert (Hperm : Permutation_rows_149 (filter_even_prefix_149 rows (Zlength rows)) sorted_rows).
  { unfold Permutation_rows_149. rewrite <- Hzl. exact PreH4. }
  assert (Hsort : string_rows_sorted_149 sorted_rows).
  { unfold string_rows_sorted_149. exact PreH3. }
  apply (problem_149_spec_z_of_sorted_prefix rows sorted_rows Hperm Hsort).
  entailer!.
  all: try assumption; try lia; try reflexivity;
       try (unfold rows_length, ptrs_length; simpl; lia).
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_4_pure_split_goal_1 : sorted_list_sum_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_sorted_list_sum_partial_solve_wit_4_pure_split_goal_2 : sorted_list_sum_partial_solve_wit_4_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_sorted_list_sum_partial_solve_wit_4_pure_split_goal_3 : sorted_list_sum_partial_solve_wit_4_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_sorted_list_sum_partial_solve_wit_4_pure_split_goal_4 : sorted_list_sum_partial_solve_wit_4_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_sorted_list_sum_partial_solve_wit_4_pure : sorted_list_sum_partial_solve_wit_4_pure.
Proof.
  right. pre_process_default. entailer!.
  all: try (unfold rows_length, ptrs_length; simpl; lia).
Qed.
