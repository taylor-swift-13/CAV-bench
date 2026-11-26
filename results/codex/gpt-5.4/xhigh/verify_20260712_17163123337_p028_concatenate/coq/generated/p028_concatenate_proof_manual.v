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
From SimpleC.EE.CAV.verify_20260712_17163123337_p028_concatenate Require Import p028_concatenate_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p028_concatenate.
Local Open Scope sac.

Lemma proof_of_concatenate_safety_wit_8 : concatenate_safety_wit_8.
Proof.
  pre_process.
  entailer!.
  - rewrite PreH15, PreH10.
    unfold row_len_z_28, concat_prefix_len_28, concat_prefix_payload_28, string_length.
    pose proof (Zlength_nonneg (row_payload_z_28 (Znth i rows nil))).
    pose proof (Zlength_nonneg (concat_rows_payload_28 (firstn (Z.to_nat i) rows))).
    lia.
  - destruct PreH12 as [Hrows_len _].
    assert (Hi_rows : i < Zlength rows) by lia.
    assert (Hi_nat : (Z.to_nat i < length rows)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      exact Hi_rows.
    }
    assert (Hfirstn_len : (length (firstn (Z.to_nat i) rows) = Z.to_nat i)%nat).
    {
      apply firstn_length_le.
      lia.
    }
    assert (Hconcat_rows_app : forall l1 l2 : list (list Z),
      concat_rows_payload_28 (l1 ++ l2) = concat_rows_payload_28 l1 ++ concat_rows_payload_28 l2).
    {
      intros l1 l2.
      induction l1 as [|x xs IH].
      - reflexivity.
      - simpl. rewrite IH, app_assoc. reflexivity.
    }
    assert (Hfirstn_succ :
      firstn (Z.to_nat (i + 1)) rows =
      firstn (Z.to_nat i) rows ++ Znth i rows nil :: nil).
    {
      replace (firstn (Z.to_nat (i + 1)) rows) with (firstn (S (Z.to_nat i)) rows).
      2:{
        rewrite Z2Nat.inj_add by lia.
        change (Z.to_nat 1) with 1%nat.
        rewrite Nat.add_1_r.
        reflexivity.
      }
      rewrite (list_split_nth _ (Z.to_nat i) (firstn (S (Z.to_nat i)) rows) nil) at 1.
      2:{
        rewrite firstn_length_le by lia.
        lia.
      }
      rewrite firstn_firstn.
      replace (Init.Nat.min (Z.to_nat i) (S (Z.to_nat i))) with (Z.to_nat i) by lia.
      rewrite nth_firstn by lia.
      change (nth (Z.to_nat i) rows nil) with (Znth i rows nil).
      rewrite skipn_all2.
      2:{
        rewrite firstn_length_le by lia.
        lia.
      }
      reflexivity.
    }
    assert (Hprefix :
      concat_prefix_len_28 rows (i + 1) =
      concat_prefix_len_28 rows i + row_len_z_28 (Znth i rows nil)).
    {
      unfold concat_prefix_len_28, concat_prefix_payload_28, row_len_z_28, string_length.
      rewrite Hfirstn_succ.
      rewrite Hconcat_rows_app.
      simpl.
      rewrite !Zlength_app.
      rewrite Zlength_nil.
      lia.
    }
    assert (Hbound := PreH13 (i + 1)).
    specialize (Hbound ltac:(lia)).
    rewrite PreH15, PreH10.
    lia.
Qed.

Lemma proof_of_concatenate_entail_wit_1 : concatenate_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold total_prefix_state_28, concat_prefix_len_28, concat_prefix_payload_28.
  simpl.
  repeat split; try apply Zlength_nonneg; lia.
Qed.

Lemma proof_of_concatenate_entail_wit_2 : concatenate_entail_wit_2.
Proof.
  pre_process.
  pose proof (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows) as Hsplit.
  specialize (Hsplit ltac:(split; lia)).
  sep_apply Hsplit.
  Intros row_ptr.
  Exists row_ptr.
  split_pure_spatial.
  - unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    cancel.
    cancel.
  - repeat split_pures.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
Qed.

Lemma proof_of_concatenate_entail_wit_3 : concatenate_entail_wit_3.
Proof.
  pre_process.
  pose proof PreH9 as Hrows_wf.
  destruct PreH9 as [Hrows_len Hwf].
  specialize (Hwf i ltac:(lia)).
  simpl in Hwf.
  destruct Hwf as [Hcstr [Hvalid [Hascii Hstrlen]]].
  assert (Hpayload :
    row_payload_z_28 (c_string (row_payload_z_28 (Znth i rows nil))) =
    row_payload_z_28 (Znth i rows nil)).
  {
    set (payload := row_payload_z_28 (Znth i rows nil)).
    change (row_payload_z_28 (c_string payload) = payload).
    unfold row_payload_z_28.
    rewrite c_string_Zlength.
    unfold string_length, naive_C_Rules.string_length.
    rewrite Zlength_correct.
    replace (Z.to_nat (Z.of_nat (length payload) + 1 - 1))
      with (length payload) by lia.
    unfold c_string.
    rewrite firstn_app.
    rewrite firstn_all.
    replace (length payload - length payload)%nat with 0%nat by lia.
    simpl.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - unfold store_string.
    rewrite Hcstr.
    rewrite Hpayload.
    rewrite c_string_Zlength.
    cancel.
    unfold string_length, naive_C_Rules.string_length.
    cancel.
  - repeat split_pures.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact Hcstr.
    + dump_pre_spatial.
      rewrite Hcstr.
      rewrite Hpayload.
      rewrite c_string_Zlength.
      unfold string_length, naive_C_Rules.string_length.
      reflexivity.
    + dump_pre_spatial. exact Hvalid.
    + dump_pre_spatial. exact Hascii.
    + dump_pre_spatial. exact Hstrlen.
    + dump_pre_spatial. exact Hrows_wf.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
Qed.
