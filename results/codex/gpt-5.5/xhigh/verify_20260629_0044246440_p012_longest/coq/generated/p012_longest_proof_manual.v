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
From SimpleC.EE.CAV.verify_20260629_0044246440_p012_longest Require Import p012_longest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_12_spec_none_z, problem_12_spec.
    left.
    split; [| reflexivity].
    destruct PreH4 as [Hrows _].
    rewrite PreH1 in Hrows.
    apply Zlength_nil_inv in Hrows.
    subst rows.
    reflexivity.
Qed.

Lemma proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold longest_prefix_z_12.
    destruct PreH4 as [Hrows _].
    split; [rewrite Hrows; lia |].
    left.
    repeat split; lia.
Qed.

Lemma proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Proof.
  left.
  pre_process.
  pose proof PreH10 as Hrows_all.
  destruct Hrows_all as [_ Hrow_wf].
  pose proof (Hrow_wf i ltac:(lia)) as Hrow_i.
  destruct Hrow_i as [Hrow_eq [Hrow_valid Hrow_bound]].
  sep_apply_l_atomic
    (CharPtrArray2.full_split_to_missing_i
       strings_pre i strings_size_pre rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    split_pure_spatial.
    + unfold StorePtrAsElement.storeA.
      rewrite sizeof_ptr.
      change (CharPtrArray2.ElemArray.full row_ptr
                (Zlength (Znth i rows nil))
                (Znth i rows nil))
        with (CharArray.full row_ptr
                (Zlength (Znth i rows nil))
                (Znth i rows nil)).
      cancel.
      cancel.
    + split_pures.
      * dump_pre_spatial; lia.
      * dump_pre_spatial; lia.
      * dump_pre_spatial; lia.
      * dump_pre_spatial; lia.
      * dump_pre_spatial; lia.
      * dump_pre_spatial; lia.
      * dump_pre_spatial; lia.
      * dump_pre_spatial; lia.
      * dump_pre_spatial; assumption.
      * dump_pre_spatial; assumption.
      * dump_pre_spatial; exact Hrow_eq.
      * dump_pre_spatial; exact Hrow_valid.
      * dump_pre_spatial; exact Hrow_bound.
      * dump_pre_spatial; unfold row_len_z_12; reflexivity.
Qed.

Lemma proof_of_longest_entail_wit_5 : longest_entail_wit_5.
Proof.
  right.
  pre_process.
  set (payload := row_payload_z_12 (Znth i rows nil)).
  change (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)
          |--
          CharArray.full row_ptr (string_length payload + 1) (c_string payload)).
  replace (Zlength (Znth i rows nil)) with (string_length payload + 1).
  - rewrite PreH13 at 1.
    subst payload.
    cancel.
  - subst payload.
    rewrite PreH13 at 2.
    unfold c_string, string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_longest_entail_wit_6 : longest_entail_wit_6.
Proof.
  right.
  pre_process.
  set (payload := row_payload_z_12 (Znth i rows nil)).
  pose proof
    (CharPtrArray2.missing_i_merge_to_full
       strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
            (Zlength (Znth i rows nil))
            (Znth i rows nil))
    with (CharArray.full row_ptr
            (Zlength (Znth i rows nil))
            (Znth i rows nil)) in Hmerge.
  replace (Zlength (Znth i rows nil))
    with (string_length payload + 1) in Hmerge.
  - rewrite PreH14 in Hmerge at 1.
    subst payload.
    rewrite sizeof_ptr.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      rewrite PreH1.
      unfold string_length.
      apply Zlength_nonneg.
  - subst payload.
    rewrite PreH14 at 2.
    unfold c_string, string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_longest_entail_wit_7_1 : longest_entail_wit_7_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold longest_prefix_z_12 in *.
    destruct PreH15 as [Hprefix_range Hprefix_case].
    destruct Hprefix_case as [[Hi0 [Hbest_idx Hbest]] |
                              [Hi_pos [[Hbest_idx_lo Hbest_idx_hi]
                                       [Hbest_eq [Hmax Hbefore]]]]].
    + subst i best_idx best.
      lia.
    + destruct PreH13 as [Hrows_len _].
      split; [rewrite Hrows_len; lia |].
      right.
      repeat split; try lia; auto.
      * intros j Hj.
        destruct (Z.eq_dec j i) as [-> | Hneq].
        -- rewrite <- PreH6.
           lia.
        -- apply Hmax.
           lia.
Qed.

Lemma proof_of_longest_entail_wit_7_2 : longest_entail_wit_7_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold longest_prefix_z_12 in *.
    destruct PreH15 as [Hprefix_range Hprefix_case].
    destruct PreH13 as [Hrows_len _].
    split; [rewrite Hrows_len; lia |].
    right.
    repeat split; try lia; auto.
    + intros j Hj.
      destruct (Z.eq_dec j i) as [-> | Hneq].
      * rewrite <- PreH6.
        lia.
      * destruct Hprefix_case as [[Hi0 [Hbest_idx Hbest]] |
                                  [Hi_pos [[Hbest_idx_lo Hbest_idx_hi]
                                           [Hbest_eq [Hmax Hbefore]]]]].
        -- lia.
        -- specialize (Hmax j ltac:(lia)).
           lia.
    + intros j Hj.
      destruct Hprefix_case as [[Hi0 [Hbest_idx Hbest]] |
                                [Hi_pos [[Hbest_idx_lo Hbest_idx_hi]
                                         [Hbest_eq [Hmax Hbefore]]]]].
      * lia.
      * specialize (Hmax j ltac:(lia)).
        lia.
Qed.

Lemma proof_of_longest_entail_wit_9 : longest_entail_wit_9.
Proof.
  left.
  pre_process.
  assert (Hi_eq : i = strings_size_pre) by lia.
  subst i.
  pose proof PreH12 as Hprefix_full.
  unfold longest_prefix_z_12 in PreH12.
  destruct PreH12 as [Hprefix_range Hprefix_case].
  destruct Hprefix_case as [[Hsize0 [Hbest_idx0 Hbest0]] |
                            [Hsize_pos [[Hbest_idx_lo Hbest_idx_hi]
                                        [Hbest_eq [Hmax Hbefore]]]]].
  - lia.
  - assert (Hnth_Znth :
      forall (A : Type) (l : list A) (d : A) (z : Z),
        0 <= z < Zlength l ->
        nth_error l (Z.to_nat z) = Some (Znth z l d)).
    { intros A l d z Hz.
      unfold Znth.
      apply nth_error_nth'.
      rewrite Zlength_correct in Hz.
      lia. }
    assert (Hstring_of_list_len :
      forall l : list Z,
        String.length (string_of_list_z_12 l) = length l).
    { induction l; simpl; auto. }
    assert (Hrow_string_len :
      forall row : list Z,
        Z.of_nat (String.length (row_string_z_12 row)) = row_len_z_12 row).
    { intro row.
      unfold row_string_z_12, row_len_z_12, string_length.
      rewrite Hstring_of_list_len.
      rewrite Zlength_correct.
      reflexivity. }
    sep_apply_l_atomic
      (CharPtrArray2.full_split_to_missing_i
         strings_pre best_idx strings_size_pre rows).
    + dump_pre_spatial.
      lia.
    + Intros row_ptr.
      Exists row_ptr.
      split_pure_spatial.
      * unfold StorePtrAsElement.storeA.
        rewrite sizeof_ptr.
        change (CharPtrArray2.ElemArray.full row_ptr
                  (Zlength (Znth best_idx rows nil))
                  (Znth best_idx rows nil))
          with (CharArray.full row_ptr
                  (Zlength (Znth best_idx rows nil))
                  (Znth best_idx rows nil)).
        cancel.
        cancel.
      * split_pures.
        -- dump_pre_spatial; lia.
        -- dump_pre_spatial; lia.
        -- dump_pre_spatial; lia.
        -- dump_pre_spatial; lia.
        -- dump_pre_spatial; assumption.
        -- dump_pre_spatial; assumption.
        -- dump_pre_spatial.
           unfold problem_12_spec_some_z, problem_12_spec.
           right.
           exists (row_string_z_12 (Znth best_idx rows nil)).
           exists (Z.to_nat best_idx).
           split; [reflexivity |].
           split.
           ++ unfold rows_to_strings_z_12.
              rewrite length_map.
              destruct PreH10 as [Hrows_len _].
              rewrite Zlength_correct in Hrows_len.
              lia.
           ++ split.
              ** unfold rows_to_strings_z_12.
                 rewrite length_map.
                 destruct PreH10 as [Hrows_len _].
                 rewrite Zlength_correct in Hrows_len.
                 lia.
              ** split.
                 --- unfold rows_to_strings_z_12.
                     rewrite nth_error_map.
                     rewrite (Hnth_Znth (list Z) rows nil best_idx); [reflexivity |].
                     destruct PreH10 as [Hrows_len _].
                     rewrite Hrows_len.
                     lia.
                 --- split.
                     { intros j Hj.
                       exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
                       intro Hnth_j.
                       apply Nat2Z.inj_le.
                       rewrite !Hrow_string_len.
                       rewrite <- Hbest_eq.
                       apply Hmax.
                       unfold rows_to_strings_z_12 in Hj.
                       rewrite length_map in Hj.
                       destruct PreH10 as [Hrows_len _].
                       rewrite Zlength_correct in Hrows_len.
                       lia. }
                     { intros j Hj.
                       exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
                       intro Hnth_j.
                       apply Nat2Z.inj_lt.
                       rewrite !Hrow_string_len.
                       rewrite <- Hbest_eq.
                       apply Hbefore.
                       lia. }
Qed.
