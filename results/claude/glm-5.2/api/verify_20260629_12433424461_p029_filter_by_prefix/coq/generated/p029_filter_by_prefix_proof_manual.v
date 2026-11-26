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
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260629_12433424461_p029_filter_by_prefix Require Import p029_filter_by_prefix_goal.
From SimpleC.EE.CAV.verify_20260629_12433424461_p029_filter_by_prefix Require Import p029_filter_by_prefix_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p029_filter_by_prefix.
Local Open Scope sac.

Lemma proof_of_filter_by_prefix_entail_wit_1 : filter_by_prefix_entail_wit_1.
Proof.
  pre_process. Exists (@nil Z). Exists (@nil (@list Z)). unfold store_string.
  sep_apply PtrArray.undef_full_to_undef_seg. rewrite (PtrArray.seg_empty retval_3 0 0).
  entailer!.
  unfold filter_prefix_state_29. split.
  - pose proof PreH7. unfold rows_well_formed_29 in H. destruct H as [Hlen _]. lia.
  - unfold filter_prefix_prefix_29. simpl. reflexivity.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_2 : filter_by_prefix_entail_wit_2.
Proof.
  pre_process.
  assert (Hi : 0 <= i < strings_size_pre) by (split; [exact PreH2 | exact PreH1]).
  sep_apply (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows Hi).
  Intros row_ptr.
  Exists row_ptr. Exists output_ptrs_2. Exists output_rows_2. unfold store_string.
  entailer!.
  unfold StorePtrAsElement.storeA. rewrite sizeof_ptr. entailer!.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_3 : filter_by_prefix_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2. Exists output_rows_2. Exists (row_payload_z_29 (Znth i rows nil)).
  unfold store_string. split_pure_spatial.
  - assert (Heq_row : Znth i rows nil = c_string (row_payload_z_29 (Znth i rows nil))).
    { pose proof PreH8 as Hrwf. unfold rows_well_formed_29 in Hrwf. destruct Hrwf as [_ Hwf]. specialize (Hwf i).
      assert (Hi : 0 <= i < strings_size_pre) by (split; [exact PreH1 | exact PreH2]). apply Hwf in Hi.
      unfold row_payload_z_29 in Hi. destruct Hi as [Hrow _ _]. exact Hrow. }
    assert (Heq_len : Zlength (Znth i rows nil) = string_length (row_payload_z_29 (Znth i rows nil)) + 1).
    { rewrite Heq_row at 1. unfold c_string, string_length. rewrite Zlength_app. cbn. lia. }
    rewrite <- Heq_row. rewrite <- Heq_len.
    cancel (PtrArray.seg data 0 output_size output_ptrs_2).
    cancel (PtrArray.undef_seg data output_size strings_size_pre).
    cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    cancel (CharArray.full prefix_pre (string_length prefix_l + 1) (c_string prefix_l)).
    repeat entailer!.
  - split_pure_and_solve.
    + dump_pre_spatial. pose proof PreH8 as Hrwf. unfold rows_well_formed_29 in Hrwf. destruct Hrwf as [_ Hwf]. specialize (Hwf i). assert (Hi : 0 <= i < strings_size_pre) by (split; [exact PreH1 | exact PreH2]). apply Hwf in Hi. unfold row_payload_z_29 in Hi. destruct Hi as [Hrow _ _]. exact Hrow.
    + dump_pre_spatial. pose proof PreH8 as Hrwf. unfold rows_well_formed_29 in Hrwf. destruct Hrwf as [_ Hwf]. specialize (Hwf i). assert (Hi : 0 <= i < strings_size_pre) by (split; [exact PreH1 | exact PreH2]). apply Hwf in Hi. destruct Hi as [_ [Hval _] _]. exact Hval.
    + dump_pre_spatial. pose proof PreH8 as Hrwf. unfold rows_well_formed_29 in Hrwf. destruct Hrwf as [_ Hwf]. specialize (Hwf i). assert (Hi : 0 <= i < strings_size_pre) by (split; [exact PreH1 | exact PreH2]). apply Hwf in Hi. destruct Hi as [_ [_ Hlen] _]. exact Hlen.
    + dump_pre_spatial. pose proof PreH8 as Hrwf. unfold rows_well_formed_29 in Hrwf. destruct Hrwf as [_ Hwf]. specialize (Hwf i). assert (Hi : 0 <= i < strings_size_pre) by (split; [exact PreH1 | exact PreH2]). apply Hwf in Hi. cbn in Hi. destruct Hi as [Hrow _ _].
    assert (Hzl : Zlength (Znth i rows nil) = Zlength (c_string (row_payload_z_29 (Znth i rows nil)))) by (rewrite Hrow at 1; reflexivity).
    rewrite Hzl. unfold c_string, string_length. rewrite Zlength_app. cbn. lia.
  all: try solve [dump_pre_spatial; rewrite PreH6; apply string_length_nonneg | dump_pre_spatial; rewrite PreH6; exact PreH10 | dump_pre_spatial; auto | dump_pre_spatial; lia].
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_4_1 : filter_by_prefix_entail_wit_4_1.
Proof.
  pre_process.
  Exists (app output_ptrs_2 (cons row_ptr nil)).
  Exists (app output_rows_2 (cons (Znth i rows nil) nil)). unfold store_string.
  rewrite replace_Znth_Znth by lia.
  sep_apply (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)); try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  unfold StorePtrAsElement.storeA. rewrite sizeof_ptr. entailer!.
  split_pure_and_solve.
  + dump_pre_spatial.
    assert (Hmatch : String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 (Znth i rows nil)) = true).
    { unfold row_string_z_29. rewrite <- PreH13.
      assert (Hfa : forall k, 0 <= k < string_length prefix_l -> Znth k payload 0 = Znth k prefix_l 0).
      { intros k Hk. rewrite c_string_Znth_inside by (split; [apply string_length_nonneg | lia]).
        rewrite c_string_Znth_inside by (split; [apply string_length_nonneg | lia]).
        unfold strncmp_result in PreH2. destruct PreH2 as [j [Hj1 [Hj2 [Hj3 [Hj4 Hj5]]]]].
        destruct Hj5 as [Hj5a Hj5b]. apply Hj4. lia. }
      assert (Hlen : string_length prefix_l <= string_length payload).
      { unfold strncmp_result in PreH2. destruct PreH2 as [j [Hj1 [Hj2 [Hj3 [Hj4 Hj5]]]]].
        destruct Hj5 as [Hj5a Hj5b]. lia. }
      clear PreH2. revert Hfa Hlen.
      induction prefix_l as [|c prefix_l' IH]; intro Hlen; intro Hfa.
      - simpl. reflexivity.
      - destruct payload as [|h payload'].
        + simpl in Hlen. unfold string_length, Zlength in Hlen. rewrite Zlength_cons in Hlen. simpl in Hlen. lia.
        + assert (Hch : c = h) by (specialize (Hfa 0); assert (0 <= 0 < string_length (c :: prefix_l')) by (split; [lia | unfold string_length; rewrite Zlength_cons; simpl; lia]); apply Hfa in H0; simpl in H0; exact H0).
          simpl. rewrite Hch. apply IH.
          * unfold string_length in Hlen. rewrite Zlength_cons, Zlength_cons in Hlen. unfold string_length. lia.
          * intros k Hk1 Hk2. specialize (Hfa (k + 1)). assert (0 <= k + 1 < string_length (c :: prefix_l')) by (split; [lia | unfold string_length; rewrite Zlength_cons; simpl; lia]). apply Hfa in H0. simpl in H0. exact H0. }
    unfold filter_prefix_state_29. split.
    * pose proof PreH22. unfold rows_well_formed_29 in H. destruct H as [Hlen _]. lia.
    * pose proof PreH26. unfold filter_prefix_state_29 in H. destruct H as [_ Hstate]. rewrite Hstate.
      pose proof PreH22. unfold rows_well_formed_29 in H0. destruct H0 as [Hlen _].
      unfold filter_prefix_prefix_29.
      assert (Hfn : firstn (Z.to_nat (i + 1)) rows = firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
      { rewrite Z.to_nat_add. assert (Z.to_nat 1 = 1%nat) by reflexivity. rewrite H.
        assert (Hn : Z.to_nat i < Zlength rows) by (pose proof (Zlength_nonneg rows); unfold Zlength; rewrite Zlength_correct; lia).
        pose proof (firstn_snoc (Z.to_nat i) rows (Znth i rows nil) Hn) as Hs. rewrite Nat.add_1_r in Hs. exact Hs. }
      rewrite Hfn.
      assert (Happ : filter_prefix_rows_29 (firstn (Z.to_nat i) rows ++ [Znth i rows nil]) prefix_l =
        filter_prefix_rows_29 (firstn (Z.to_nat i) rows) prefix_l ++ (if String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 (Znth i rows nil)) then [Znth i rows nil] else nil)).
      { clear Hfn Hstate H H0 Hlen. induction (firstn (Z.to_nat i) rows) as [|h t IH]; simpl. reflexivity. rewrite IH. simpl. destruct (String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 h)); simpl; reflexivity. }
      rewrite Happ. rewrite Hmatch. simpl. reflexivity.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_4_2 : filter_by_prefix_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_ptrs_2. Exists output_rows_2. unfold store_string.
  rewrite replace_Znth_Znth by lia.
  sep_apply (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)); try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  unfold StorePtrAsElement.storeA. rewrite sizeof_ptr. entailer!.
  split_pure_and_solve.
  + dump_pre_spatial.
    assert (Hnomatch : String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 (Znth i rows nil)) = false).
    { unfold row_string_z_29. rewrite <- PreH13.
      destruct (String.prefix (string_of_list_z_29 prefix_l) (string_of_list_z_29 payload)) eqn:Heq.
      - exfalso.
        assert (Hboth : string_length prefix_l <= string_length payload /\ forall k, 0 <= k < string_length prefix_l -> Znth k payload 0 = Znth k prefix_l 0).
        { revert Heq. induction prefix_l as [|c prefix_l' IH]; intro Heq.
          - split. apply string_length_nonneg. intros k Hk. lia.
          - destruct payload as [|h payload']. simpl in Heq. inversion Heq.
            + simpl in Heq. destruct (Ascii.eqb (ascii_of_z_29 c) (ascii_of_z_29 h)) eqn:Ha.
              * assert (Hch : c = h).
                { unfold valid_string, all_ascii in PreH15. destruct PreH15 as [Hallp _].
                  unfold valid_string, all_ascii in PreH23. destruct PreH23 as [Hall _].
                  assert (0 <= c <= 127) by (specialize (Hall 0); assert (0 <= 0 < Zlength (c :: prefix_l')) by (split; [lia | rewrite Zlength_cons; simpl; lia]); apply Hall in H0; lia).
                  assert (0 <= h <= 127) by (specialize (Hallp 0); assert (0 <= 0 < Zlength (h :: payload')) by (split; [lia | rewrite Zlength_cons; simpl; lia]); apply Hallp in H0; lia).
                  apply Ascii.eqb_eq in Ha. unfold ascii_of_z_29 in Ha.
                  pose proof (nat_ascii_embedding (Z.to_nat c)). pose proof (nat_ascii_embedding (Z.to_nat h)).
                  assert (Zc : Z.to_nat c < 256) by (unfold Z.to_nat; apply Nat2Z.inj_lt; rewrite Nat2Z.id; lia).
                  assert (Zh : Z.to_nat h < 256) by (unfold Z.to_nat; apply Nat2Z.inj_lt; rewrite Nat2Z.id; lia).
                  rewrite Ha in H2. pose proof (H1 Zc). pose proof (H2 Zh). lia. }
                destruct (IH Heq) as [Hlen' Hfa'].
                split. unfold string_length. rewrite Zlength_cons, Zlength_cons. unfold string_length in Hlen'. lia.
                intros k Hk1 Hk2. destruct (Z.eqb k 0) eqn:Hk0.
                -- apply Z.eqb_eq in Hk0. subst k. simpl. exact Hch.
                -- simpl in Hfa'. apply Hfa'. split; [lia | lia]. simpl. lia.
              * inversion Heq. }
        destruct Hboth as [Hlen Hfa].
        unfold strncmp_result in PreH2. destruct PreH2 as [j [Hj1 [Hj2 [Hj3 [Hj4 Hj5]]]]].
        destruct Hj5 as [Hj5a Hj5b | [Hj5a [Hj5b Hj5c]]].
        + exact PreH1.
        + exfalso. assert (Hjm : Znth j (c_string payload) 0 = Znth j (c_string prefix_l) 0).
          { rewrite c_string_Znth_inside by (split; [apply string_length_nonneg | lia]).
            rewrite c_string_Znth_inside by (split; [apply string_length_nonneg | lia]).
            apply Hfa. split; [lia | lia]. }
          rewrite Hjm in Hj5b. lia.
      - exact Heq. }
    unfold filter_prefix_state_29. split.
    * pose proof PreH22. unfold rows_well_formed_29 in H. destruct H as [Hlen _]. lia.
    * pose proof PreH26. unfold filter_prefix_state_29 in H. destruct H as [_ Hstate]. rewrite Hstate.
      pose proof PreH22. unfold rows_well_formed_29 in H0. destruct H0 as [Hlen _].
      unfold filter_prefix_prefix_29.
      assert (Hfn : firstn (Z.to_nat (i + 1)) rows = firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
      { rewrite Z.to_nat_add. assert (Z.to_nat 1 = 1%nat) by reflexivity. rewrite H.
        assert (Hn : Z.to_nat i < Zlength rows) by (pose proof (Zlength_nonneg rows); unfold Zlength; rewrite Zlength_correct; lia).
        pose proof (firstn_snoc (Z.to_nat i) rows (Znth i rows nil) Hn) as Hs. rewrite Nat.add_1_r in Hs. exact Hs. }
      rewrite Hfn.
      assert (Happ : filter_prefix_rows_29 (firstn (Z.to_nat i) rows ++ [Znth i rows nil]) prefix_l =
        filter_prefix_rows_29 (firstn (Z.to_nat i) rows) prefix_l ++ (if String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 (Znth i rows nil)) then [Znth i rows nil] else nil)).
      { clear Hfn Hstate H H0 Hlen Hnomatch. induction (firstn (Z.to_nat i) rows) as [|h t IH]; simpl. reflexivity. rewrite IH. simpl. destruct (String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 h)); simpl; reflexivity. }
      rewrite Happ. rewrite Hnomatch. simpl. reflexivity.
Qed.

Lemma proof_of_filter_by_prefix_return_wit_1 : filter_by_prefix_return_wit_1.
Proof.
  pre_process.
  Exists data_2. Exists output_ptrs_2. Exists output_rows_2. Exists output_size_2. unfold store_string.
  entailer!.
  split_pure_and_solve.
  + dump_pre_spatial.
    assert (Hi : i = strings_size_pre) by lia. subst i.
    pose proof PreH15. unfold filter_prefix_state_29 in H. destruct H as [_ Hstate]. rewrite Hstate.
    assert (Hfn : firstn (Z.to_nat strings_size_pre) rows = rows).
    { pose proof PreH12. unfold rows_well_formed_29 in H0. destruct H0 as [Hlen _]. rewrite <- Hlen. rewrite firstn_all. reflexivity. }
    rewrite Hfn.
    unfold problem_29_spec_z, problem_29_spec.
    assert (Hm : forall rs, is_subsequence (rows_to_strings_z_29 (filter_prefix_rows_29 rs prefix_l)) (rows_to_strings_z_29 rs) /\
      (forall s, In s (rows_to_strings_z_29 (filter_prefix_rows_29 rs prefix_l)) <->
        (In s (rows_to_strings_z_29 rs) /\ String.prefix (string_of_list_z_29 prefix_l) s = true))).
    { induction rs as [|r rs' IH]; simpl. split; auto. intros s. split; [intros [] | intros [_ H]]; contradiction.
      destruct (String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 r)) eqn:Hp; simpl.
      - destruct IH as [Hsub Hiff]. split. unfold is_subsequence. simpl. right. exact Hsub.
        intros s. split.
        + intros [Heq | Hin]. subst s. split; [left; reflexivity | exact Hp]. apply Hiff in Hin. destruct Hin as [Hin1 Hin2]. split; [right; exact Hin1 | exact Hin2].
        + intros [Hin1 Hin2]. destruct Hin1 as [Heq | Hin1]. subst s. left. reflexivity. right. apply Hiff. split; [exact Hin1 | exact Hin2].
      - destruct IH as [Hsub Hiff]. split. exact Hsub.
        intros s. split.
        + intros Hin. apply Hiff in Hin. destruct Hin as [Hin1 Hin2]. split; [right; exact Hin1 | exact Hin2].
        + intros [Hin1 Hin2]. destruct Hin1 as [Heq | Hin1]. subst s. rewrite Hp in Hin2. contradiction. right. apply Hiff. split; [exact Hin1 | exact Hin2]. }
    destruct Hm as [Hsub Hiff]. split; auto.
Qed.
