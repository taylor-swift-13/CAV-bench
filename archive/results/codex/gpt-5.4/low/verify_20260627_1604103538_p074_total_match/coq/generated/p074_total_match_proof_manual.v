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
From SimpleC.EE.CAV.verify_20260627_1604103538_p074_total_match Require Import p074_total_match_goal.
From SimpleC.EE.CAV.verify_20260627_1604103538_p074_total_match Require Import p074_total_match_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Local Open Scope sac.

Ltac c74_row_facts :=
  match goal with
  | Hwf : rows_well_formed_74 ?rs ?n |- context[row_payload_z_74 (Znth ?i ?rs nil)] =>
      let Hrow := fresh "Hrow" in
      let Hvalid := fresh "Hvalid" in
      let Hlt := fresh "Hlt" in
      let Hlen := fresh "Hlen" in
      pose proof (rows_well_formed_74_row rs n i Hwf ltac:(lia))
        as [Hrow [Hvalid [Hlt Hlen]]]
  end.

Lemma proof_of_total_match_safety_wit_4 : total_match_safety_wit_4.
Proof.
  unfold total_match_safety_wit_4.
  left; intros.
  unfold total_prefix_state_74 in *.
  entailer!.
  - assert (Hi_rows : 0 <= i < Zlength rows1).
    {
      destruct PreH10 as [Hlen _].
      rewrite Hlen.
      lia.
    }
    pose proof (total_prefix_state_74_step rows1 i num1 len PreH13 Hi_rows PreH3) as Hstep.
    pose proof (total_prefix_state_74_bound rows1 (i + 1) (num1 + len) Hstep) as Hbound.
    destruct PreH10 as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [Hsum _].
    lia.
  - pose proof (total_prefix_state_74_nonneg rows1 i num1 PreH13) as Hnonneg.
    lia.
Qed.

Lemma proof_of_total_match_safety_wit_7 : total_match_safety_wit_7.
Proof.
  unfold total_match_safety_wit_7.
  left; intros.
  unfold total_prefix_state_74 in *.
  entailer!.
  - assert (Hi_rows : 0 <= i < Zlength rows2).
    {
      destruct PreH11 as [Hlen _].
      rewrite Hlen.
      lia.
    }
    pose proof (total_prefix_state_74_step rows2 i num2 len PreH14 Hi_rows PreH3) as Hstep.
    pose proof (total_prefix_state_74_bound rows2 (i + 1) (num2 + len) Hstep) as Hbound.
    destruct PreH11 as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [Hsum _].
    lia.
  - pose proof (total_prefix_state_74_nonneg rows2 i num2 PreH14) as Hnonneg.
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  apply total_prefix_state_74_initial.
Qed.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    lst1_pre i lst1_size_pre rows1).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows1 nil)) (Znth i rows1 nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows1 nil))
        (Znth i rows1 nil)).
    entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  c74_row_facts.
  unfold store_string.
  rewrite <- Hlen, <- Hrow.
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  - unfold row_len_z_74.
    lia.
  - unfold store_string.
    entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      lst1_pre i lst1_size_pre row_ptr rows1 (Znth i rows1 nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows1 nil)) (Znth i rows1 nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows1 nil))
        (Znth i rows1 nil)) in Hmerge.
    rewrite sizeof_ptr in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    entailer!.
  - pose proof (total_prefix_state_74_nonneg rows1 i num1 PreH13).
    lia.
  - assert (Hi_rows : 0 <= i < Zlength rows1).
    {
      destruct PreH10 as [Hlen _].
      rewrite Hlen.
      lia.
    }
    eapply total_prefix_state_74_step; eauto; lia.
Qed.

Lemma proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  - rewrite PreH13.
    apply total_prefix_state_74_initial.
  - assert (i = lst1_size_pre) by lia.
    subst i.
    exact PreH11.
Qed.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    lst2_pre i lst2_size_pre rows2).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows2 nil)) (Znth i rows2 nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows2 nil))
        (Znth i rows2 nil)).
    entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  c74_row_facts.
  unfold store_string.
  rewrite <- Hlen, <- Hrow.
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_9 : total_match_entail_wit_9.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  - unfold row_len_z_74.
    lia.
  - unfold store_string.
    entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_10 : total_match_entail_wit_10.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      lst2_pre i lst2_size_pre row_ptr rows2 (Znth i rows2 nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows2 nil)) (Znth i rows2 nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows2 nil))
        (Znth i rows2 nil)) in Hmerge.
    rewrite sizeof_ptr in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    entailer!.
  - assert (Hi_rows : 0 <= i < Zlength rows2).
    {
      destruct PreH11 as [Hlen _].
      rewrite Hlen.
      lia.
    }
    eapply total_prefix_state_74_step; eauto; lia.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  pre_process_default.
  left.
  Exists lst1_pre, rows1, lst1_size_pre.
  entailer!.
  apply problem_74_spec_z_rows1.
  rewrite PreH14.
  rewrite PreH13.
  lia.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  pre_process_default.
  right.
  Exists lst2_pre, rows2, lst2_size_pre.
  entailer!.
  apply problem_74_spec_z_rows2.
  rewrite PreH14.
  rewrite PreH13.
  lia.
Qed.
