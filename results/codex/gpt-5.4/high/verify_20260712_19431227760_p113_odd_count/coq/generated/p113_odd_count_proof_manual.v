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
From SimpleC.EE.CAV.verify_20260712_19431227760_p113_odd_count Require Import p113_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p113_odd_count.
Local Open Scope sac.

Lemma proof_of_odd_count_safety_wit_19 : odd_count_safety_wit_19.
Proof.
  pre_process.
  assert (Hcount_len: forall l, 0 <= count_odd_digits_payload_113 l <= Zlength l).
  {
    intro l.
    induction l as [|a l IH]; simpl.
    - rewrite Zlength_nil. lia.
    - destruct IH as [IHlo IHhi].
      destruct (is_odd_digit_z_113 a); rewrite Zlength_cons; lia.
  }
  assert (Hbound: 0 <= odd_digit_count_prefix_113 (row_payload_z_113 (row_at_113 i rows)) j <= j).
  {
    unfold odd_digit_count_prefix_113.
    specialize (Hcount_len (sublist 0 j (row_payload_z_113 (row_at_113 i rows)))).
    destruct Hcount_len as [Hlo Hhi].
    split; [exact Hlo|].
    eapply Z.le_trans; [exact Hhi|].
    rewrite Zlength_sublist.
    2: split; [lia|unfold string_length in PreH12; lia].
    lia.
  }
  assert (Hsum_bounds: 0 <= sum <= j).
  {
    rewrite PreH13.
    exact Hbound.
  }
  split_pures.
  - entailer!; lia.
  - entailer!; lia.
Qed.

Lemma proof_of_odd_count_safety_wit_25 : odd_count_safety_wit_25.
Proof.
  pre_process.
  split_pures.
  - assert (Hsumrow: sum = odd_digit_count_row_113 (row_at_113 i rows)).
    {
      assert (Hj: j = string_length (row_payload_z_113 (row_at_113 i rows))) by lia.
      unfold odd_digit_count_prefix_113, odd_digit_count_row_113 in *.
      rewrite Hj in PreH12.
      unfold string_length in PreH12.
      rewrite sublist_self in PreH12 by lia.
      exact PreH12.
    }
	    pose proof (PreH15 i) as Hlen.
	    specialize (Hlen ltac:(lia)).
	    rewrite <- Hsumrow in Hlen.
	    rewrite <- PreH1 in Hlen.
	    entailer!; lia.
	  - pose proof (Zlength_nonneg (decimal_digits_113 sum)) as Hdigits.
	    rewrite <- PreH1 in Hdigits.
	    entailer!; lia.
Qed.

Lemma proof_of_odd_count_safety_wit_26 : odd_count_safety_wit_26.
Proof.
  pre_process.
  split_pures.
  - assert (Hsumrow: sum = odd_digit_count_row_113 (row_at_113 i rows)).
    {
      assert (Hj: j = string_length (row_payload_z_113 (row_at_113 i rows))) by lia.
      unfold odd_digit_count_prefix_113, odd_digit_count_row_113 in *.
      rewrite Hj in PreH12.
      unfold string_length in PreH12.
      rewrite sublist_self in PreH12 by lia.
      exact PreH12.
    }
    pose proof (PreH15 i) as Hlen.
    specialize (Hlen ltac:(lia)).
    rewrite <- Hsumrow in Hlen.
    rewrite <- PreH1 in Hlen.
    entailer!; lia.
  - pose proof (Zlength_nonneg (decimal_digits_113 sum)) as Hdigits.
    rewrite <- PreH1 in Hdigits.
    entailer!; lia.
Qed.

Lemma proof_of_odd_count_safety_wit_27 : odd_count_safety_wit_27.
Proof.
  pre_process.
  split_pures.
  - assert (Hsumrow: sum = odd_digit_count_row_113 (row_at_113 i rows)).
    {
      assert (Hj: j = string_length (row_payload_z_113 (row_at_113 i rows))) by lia.
      unfold odd_digit_count_prefix_113, odd_digit_count_row_113 in *.
      rewrite Hj in PreH12.
      unfold string_length in PreH12.
      rewrite sublist_self in PreH12 by lia.
      exact PreH12.
    }
    pose proof (PreH15 i) as Hlen.
    specialize (Hlen ltac:(lia)).
    rewrite <- Hsumrow in Hlen.
    rewrite <- PreH1 in Hlen.
    entailer!; lia.
  - pose proof (Zlength_nonneg (decimal_digits_113 sum)) as Hdigits.
    rewrite <- PreH1 in Hdigits.
    entailer!; lia.
Qed.

Lemma proof_of_odd_count_safety_wit_31 : odd_count_safety_wit_31.
Proof.
  pre_process.
  split_pures.
  - assert (Hsumrow: sum = odd_digit_count_row_113 (row_at_113 i rows)).
    {
      assert (Hj: j = string_length (row_payload_z_113 (row_at_113 i rows))) by lia.
      unfold odd_digit_count_prefix_113, odd_digit_count_row_113 in *.
      rewrite Hj in PreH12.
      unfold string_length in PreH12.
      rewrite sublist_self in PreH12 by lia.
      exact PreH12.
    }
	    pose proof (PreH15 i) as Hlen.
	    specialize (Hlen ltac:(lia)).
	    rewrite <- Hsumrow in Hlen.
	    rewrite <- PreH1 in Hlen.
	    entailer!; lia.
	  - pose proof (Zlength_nonneg (decimal_digits_113 sum)) as Hdigits.
	    rewrite <- PreH1 in Hdigits.
	    entailer!; lia.
Qed.

Lemma proof_of_odd_count_safety_wit_37 : odd_count_safety_wit_37.
Proof.
  pre_process.
  split_pures.
  - assert (Hkge: 0 <= k).
    {
      unfold template_fill_state_113 in PreH32.
      destruct PreH32 as [_ [_ Hk]].
      rewrite Hk.
      apply Zlength_nonneg.
	    }
	    pose proof (PreH25 i) as Hrowlen.
	    specialize (Hrowlen ltac:(lia)).
	    rewrite PreH18 in PreH22.
	    entailer!; lia.
  - assert (Hkge: 0 <= k).
    {
      unfold template_fill_state_113 in PreH32.
      destruct PreH32 as [_ [_ Hk]].
      rewrite Hk.
      apply Zlength_nonneg.
    }
	    entailer!; lia.
Qed.

Lemma proof_of_odd_count_safety_wit_38 : odd_count_safety_wit_38.
Proof.
  pre_process.
  split_pures.
  - assert (Hkge: 0 <= k).
    {
      unfold template_fill_state_113 in PreH31.
      destruct PreH31 as [_ [_ Hk]].
      rewrite Hk.
      apply Zlength_nonneg.
	    }
	    pose proof (PreH24 i) as Hrowlen.
	    specialize (Hrowlen ltac:(lia)).
	    rewrite PreH15 in PreH21.
	    entailer!; lia.
  - assert (Hkge: 0 <= k).
    {
      unfold template_fill_state_113 in PreH31.
      destruct PreH31 as [_ [_ Hk]].
      rewrite Hk.
      apply Zlength_nonneg.
    }
	    entailer!; lia.
Qed.

Lemma proof_of_odd_count_entail_wit_1 : odd_count_entail_wit_1.
Proof.
  pre_process.
  sep_apply PtrArray.undef_full_to_undef_seg.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  unfold odd_count_state_113, odd_count_rows_113.
  simpl.
  rewrite (PtrArray.seg_empty retval_2 0 0).
  change (odd_count_rows_heap_113 (@nil Z) (@nil (list Z))) with emp.
  entailer!.
  - apply Zlength_nonneg.
  - rewrite Z.add_0_r. unfold template_literal_113. reflexivity.
Qed.

Lemma proof_of_odd_count_entail_wit_2 : odd_count_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst_pre i lst_size_pre rows).
  - entailer!; lia.
  - Intros row_ptr.
    Exists row_ptr.
    Exists output_ptrs_2.
    Exists output_rows_2.
    pose proof PreH8 as Hrows_wf.
    destruct PreH8 as [Hrows Hwf].
    specialize (Hwf i ltac:(lia)).
    destruct Hwf as [Hroweq [Hvalid [Hascii Hlen]]].
    unfold row_at_113.
    rewrite (Znth_indep rows i nil_z_113 nil) by lia.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change
      (CharPtrArray2.ElemArray.full row_ptr
         (Zlength (Znth i rows nil))
         (Znth i rows nil))
      with
      (CharArray.full row_ptr
         (Zlength (Znth i rows nil))
         (Znth i rows nil)).
    assert (Hvalid_std : valid_string (row_payload_z_113 (Znth i rows nil))).
    {
      unfold valid_string, all_ascii, no_inner_nul.
      unfold naive_C_Rules.valid_string in Hvalid.
      rewrite Forall_forall in Hvalid.
      split.
      - exact Hascii.
      - intros k Hk.
        pose proof (Hvalid (Znth k (row_payload_z_113 (Znth i rows nil)) 0)) as Hchar.
        assert (Hin : In (Znth k (row_payload_z_113 (Znth i rows nil)) 0)
                        (row_payload_z_113 (Znth i rows nil))).
        {
          change
            (In (nth (Z.to_nat k) (row_payload_z_113 (Znth i rows nil)) 0)
               (row_payload_z_113 (Znth i rows nil))).
          apply nth_In.
          replace (Datatypes.length (row_payload_z_113 (Znth i rows nil)))
            with (Z.to_nat (Zlength (row_payload_z_113 (Znth i rows nil)))).
          - apply (proj1
                     (Z2Nat.inj_lt
                        k
                        (Zlength (row_payload_z_113 (Znth i rows nil)))
                        ltac:(lia)
                        ltac:(apply Zlength_nonneg))).
            lia.
          - rewrite Zlength_correct, Nat2Z.id. reflexivity.
        }
        specialize (Hchar Hin).
        unfold naive_C_Rules.valid_char in Hchar.
        lia.
    }
    entailer!.
Qed.

Lemma proof_of_odd_count_entail_wit_3 : odd_count_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  set (payload := row_payload_z_113 (row_at_113 i rows)).
  replace (row_at_113 i rows) with (c_string payload) by
    (unfold payload; symmetry; exact PreH14).
  replace (Zlength (c_string payload)) with (Zlength payload + 1) by
    (unfold c_string; rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  unfold store_string, string_length, payload.
  entailer!.
Qed.

Lemma proof_of_odd_count_entail_wit_4 : odd_count_entail_wit_4.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  rewrite PreH1.
  unfold string_length.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_odd_count_entail_wit_5_1 : odd_count_entail_wit_5_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_5_2 : odd_count_entail_wit_5_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_5_3 : odd_count_entail_wit_5_3.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_5_4 : odd_count_entail_wit_5_4.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_6 : odd_count_entail_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_7 : odd_count_entail_wit_7.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_8 : odd_count_entail_wit_8.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_9 : odd_count_entail_wit_9.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_10_1 : odd_count_entail_wit_10_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_10_2 : odd_count_entail_wit_10_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_11 : odd_count_entail_wit_11.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_12 : odd_count_entail_wit_12.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_return_wit_1 : odd_count_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_partial_solve_wit_5_pure : odd_count_partial_solve_wit_5_pure.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_partial_solve_wit_6_pure : odd_count_partial_solve_wit_6_pure.
Proof. pre_process. Qed.
