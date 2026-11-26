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
From SimpleC.EE.CAV.proof_20260629_23053515350_p012_longest Require Import p012_longest_goal.
From SimpleC.EE.CAV.proof_20260629_23053515350_p012_longest Require Import p012_longest_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.

Lemma proof_of_longest_entail_wit_1_split_goal_1 : longest_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold longest_prefix_z_12.
  entailer!.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - unfold longest_prefix_z_12.
    entailer!.
    apply Zlength_nonneg.
Qed.

Lemma proof_of_longest_entail_wit_2_split_goal_spatial : longest_entail_wit_2_split_goal_spatial.
Proof.
  pre_process.
  pose proof PreH9 as Hwf.
  unfold rows_well_formed_12 in Hwf.
  destruct Hwf as [Hlen _].
  assert (0 <= i < Zlength rows) by lia.
  rewrite (Znth_indep rows i __default__List_Z nil) by exact H.
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Proof.
  right.
  exact proof_of_longest_entail_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_longest_entail_wit_3_split_goal_1 : longest_entail_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_12 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i ltac:(lia)).
  destruct Hwf as [Hrow _].
  set (payload := row_payload_z_12 (Znth i rows nil)).
  change (Zlength (Znth i rows nil) = string_length payload + 1).
  rewrite Hrow.
  subst payload.
  unfold c_string, string_length.
  rewrite Zlength_app.
  rewrite Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_longest_entail_wit_3_split_goal_2 : longest_entail_wit_3_split_goal_2.
Proof.
  pre_process.
  entailer!.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_12 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i ltac:(lia)).
  destruct Hwf as [_ [_ Hlen]].
  exact Hlen.
Qed.

Lemma proof_of_longest_entail_wit_3_split_goal_3 : longest_entail_wit_3_split_goal_3.
Proof.
  pre_process.
  entailer!.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_12 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i ltac:(lia)).
  destruct Hwf as [_ [Hvalid _]].
  exact Hvalid.
Qed.

Lemma proof_of_longest_entail_wit_3_split_goal_spatial : longest_entail_wit_3_split_goal_spatial.
Proof.
  pre_process.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_12 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i ltac:(lia)).
  destruct Hwf as [Hrow _].
  set (payload := row_payload_z_12 (Znth i rows nil)).
  replace (Zlength (Znth i rows nil))
    with (string_length payload + 1).
  2: {
    rewrite Hrow.
    subst payload.
    unfold c_string, string_length.
    rewrite Zlength_app.
    rewrite Zlength_cons, Zlength_nil.
    lia.
  }
  replace (Znth i rows nil)
    with (c_string payload) by (subst payload; symmetry; exact Hrow).
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - exact (proof_of_longest_entail_wit_3_split_goal_spatial
      strings_size_pre rows row_ptr i len best best_idx
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
  - split_pures.
    + exact (proof_of_longest_entail_wit_3_split_goal_1
        strings_size_pre rows row_ptr i len best best_idx
        PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
    + exact (proof_of_longest_entail_wit_3_split_goal_2
        strings_size_pre rows row_ptr i len best best_idx
        PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
    + exact (proof_of_longest_entail_wit_3_split_goal_3
        strings_size_pre rows row_ptr i len best best_idx
        PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
Qed.

Lemma proof_of_longest_entail_wit_4_split_goal_1 : longest_entail_wit_4_split_goal_1.
Proof.
  pre_process.
  entailer!.
  rewrite PreH1.
  unfold string_length.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_longest_entail_wit_4_split_goal_2 : longest_entail_wit_4_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_longest_entail_wit_4_split_goal_spatial : longest_entail_wit_4_split_goal_spatial.
Proof.
  pre_process.
  assert (Hpayload : forall s, row_payload_z_12 (c_string s) = s).
  {
    intro s.
    unfold row_payload_z_12, c_string.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    replace (Z.to_nat (Zlength s + Z.succ 0 - 1)) with (length s).
    - replace (length s) with (length s + 0)%nat by lia.
      rewrite firstn_app_2.
      simpl.
      rewrite app_nil_r.
      reflexivity.
    - rewrite Zlength_correct.
      lia.
  }
  rewrite PreH14.
  pose proof PreH9 as Hwf.
  unfold rows_well_formed_12 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i ltac:(lia)).
  destruct Hwf as [Hrow _].
  rewrite Hrow.
  rewrite Hpayload.
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_4 : longest_entail_wit_4.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - exact (proof_of_longest_entail_wit_4_split_goal_spatial
      strings_size_pre rows row_ptr i len best best_idx retval
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14).
  - split_pures.
    + exact (proof_of_longest_entail_wit_4_split_goal_1
        strings_size_pre rows row_ptr i len best best_idx retval
        PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14).
    + exact (proof_of_longest_entail_wit_4_split_goal_2
        strings_size_pre rows row_ptr i len best best_idx retval
        PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14).
Qed.

Lemma proof_of_longest_entail_wit_5_1_split_goal_1 : longest_entail_wit_5_1_split_goal_1.
Proof.
  pre_process.
  unfold longest_prefix_z_12 in *.
  entailer!.
  - pose proof PreH10 as Hwf.
    unfold rows_well_formed_12 in Hwf.
    destruct Hwf as [Hlen _].
    lia.
  - destruct PreH12 as [_ Hcase].
    destruct Hcase as [[-> [-> ->]] | Hpos].
    + exfalso. lia.
    + destruct Hpos as [Hik [Hbestidx [Hbestlen [Hmax Hfirst]]]].
      right.
      split; [lia |].
      split; [lia |].
      split; [exact Hbestlen |].
      split.
      * intros j Hj.
        destruct (Z_lt_ge_dec j i).
        -- apply Hmax; lia.
        -- assert (j = i) by lia.
           subst j.
           rewrite <- PreH7.
           lia.
      * intros j Hj.
        apply Hfirst; lia.
Qed.

Lemma proof_of_longest_entail_wit_5_1_split_goal_spatial : longest_entail_wit_5_1_split_goal_spatial.
Proof.
  pre_process.
  eapply derivable1_trans with
    (y := StorePtrAsElement.storeA strings_pre i row_ptr **
          CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil) **
          CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
  - unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    entailer!.
  - sep_apply (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)); try lia.
    rewrite replace_Znth_Znth by lia.
    entailer!.
Qed.

Lemma proof_of_longest_entail_wit_5_1 : longest_entail_wit_5_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - eapply derivable1_trans with
      (y := StorePtrAsElement.storeA strings_pre i row_ptr **
            CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil) **
            CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    + unfold StorePtrAsElement.storeA.
      rewrite sizeof_ptr.
      entailer!.
    + sep_apply (CharPtrArray2.missing_i_merge_to_full
        strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)); try lia.
      rewrite replace_Znth_Znth by lia.
      entailer!.
  - eapply derivable1_trans.
    + apply derivable1_sepcon_assoc1.
    + exact (proof_of_longest_entail_wit_5_1_split_goal_1
        strings_size_pre strings_pre rows row_ptr i len best best_idx
        PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.

Lemma proof_of_longest_entail_wit_5_2_split_goal_1 : longest_entail_wit_5_2_split_goal_1.
Proof.
  pre_process.
  unfold longest_prefix_z_12 in *.
  entailer!.
  - pose proof PreH10 as Hwf.
    unfold rows_well_formed_12 in Hwf.
    destruct Hwf as [Hlen _].
    lia.
  - right.
    split; [lia |].
    split; [split; lia |].
    split; [exact PreH7 |].
    split.
    * intros j Hj.
      destruct (Z_lt_ge_dec j i).
      -- destruct PreH12 as [_ Hcase].
         destruct Hcase as [[-> [-> ->]] | Hpos].
         ++ exfalso. lia.
         ++ destruct Hpos as [_ [_ [_ [Hmax _]]]].
            specialize (Hmax j).
            lia.
      -- assert (j = i) by lia.
         subst j.
         rewrite <- PreH7.
         lia.
    * intros j Hj.
      destruct PreH12 as [_ Hcase].
      destruct Hcase as [[-> [-> ->]] | Hpos].
      -- lia.
      -- destruct Hpos as [_ [_ [_ [Hmax _]]]].
         specialize (Hmax j).
         lia.
Qed.

Lemma proof_of_longest_entail_wit_5_2_split_goal_spatial : longest_entail_wit_5_2_split_goal_spatial.
Proof.
  pre_process.
  eapply derivable1_trans with
    (y := StorePtrAsElement.storeA strings_pre i row_ptr **
          CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil) **
          CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
  - unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    entailer!.
  - sep_apply (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)); try lia.
    rewrite replace_Znth_Znth by lia.
    entailer!.
Qed.

Lemma proof_of_longest_entail_wit_5_2 : longest_entail_wit_5_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - eapply derivable1_trans with
      (y := StorePtrAsElement.storeA strings_pre i row_ptr **
            CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil) **
            CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    + unfold StorePtrAsElement.storeA.
      rewrite sizeof_ptr.
      entailer!.
    + sep_apply (CharPtrArray2.missing_i_merge_to_full
        strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)); try lia.
      rewrite replace_Znth_Znth by lia.
      entailer!.
  - eapply derivable1_trans.
    + apply derivable1_sepcon_assoc1.
    + exact (proof_of_longest_entail_wit_5_2_split_goal_1
        strings_size_pre strings_pre rows row_ptr i len best best_idx
        PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.

Lemma proof_of_longest_entail_wit_7 : longest_entail_wit_7.
Proof.
  left.
  pre_process.
  assert (Hi : i = strings_size_pre) by lia.
  subst i.
  unfold longest_prefix_z_12 in PreH10.
  destruct PreH10 as [_ Hcase].
  destruct Hcase as [[Hbad [_ _]] | Hpos].
  { lia. }
  destruct Hpos as [Hn [Hbestidx [Hbestlen [Hmax Hfirst]]]].
  assert (Hstrlen_nat :
    forall l, String.length (string_of_list_z_12 l) = length l).
  {
    intro l.
    induction l as [|a l IH]; simpl.
    - reflexivity.
    - now rewrite IH.
  }
  assert (Hstrlen :
    forall l, Z.of_nat (String.length (string_of_list_z_12 l)) = Zlength l).
  {
    intro l.
    rewrite Hstrlen_nat.
    rewrite Zlength_correct.
    reflexivity.
  }
  assert (Hrow_strlen :
    forall row, Z.of_nat (String.length (row_string_z_12 row)) = row_len_z_12 row).
  {
    intro row.
    unfold row_string_z_12, row_len_z_12.
    rewrite Hstrlen.
    reflexivity.
  }
  pose proof Hbestlen as Hbestlen_eq.
  assert (Hspec : problem_12_spec_some_z rows best_idx).
  {
    unfold problem_12_spec_some_z, problem_12_spec, rows_to_strings_z_12.
    right.
    exists (row_string_z_12 (Znth best_idx rows nil)).
    exists (Z.to_nat best_idx).
    split; [reflexivity |].
    split.
    - rewrite map_length.
      pose proof PreH8 as Hwf.
      unfold rows_well_formed_12 in Hwf.
      destruct Hwf as [Hrows _].
      destruct rows as [|row rows']; simpl in *.
      + rewrite Zlength_nil in Hrows. lia.
      + lia.
    - split.
      + rewrite map_length.
        pose proof PreH8 as Hwf.
        unfold rows_well_formed_12 in Hwf.
        destruct Hwf as [Hrows _].
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
      + split.
        * rewrite nth_error_map.
          rewrite nth_error_nth' with (d := nil).
          -- unfold Znth. reflexivity.
          -- pose proof PreH8 as Hwf.
             unfold rows_well_formed_12 in Hwf.
             destruct Hwf as [Hrows _].
             apply Nat2Z.inj_lt.
             rewrite Z2Nat.id by lia.
             rewrite <- Zlength_correct.
             lia.
        * split.
          -- intros j Hj.
             exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
             intro Hnth.
             rewrite nth_error_map in Hnth.
             rewrite nth_error_nth' with (d := nil) in Hnth.
             2: {
               rewrite map_length in Hj.
               exact Hj.
             }
             unfold Znth in Hnth.
             inversion Hnth; subst.
             apply Nat2Z.inj_le.
             rewrite !Hrow_strlen.
             apply Hmax.
             pose proof PreH8 as Hwf.
             unfold rows_well_formed_12 in Hwf.
             destruct Hwf as [Hrows _].
             rewrite map_length in Hj.
             apply Nat2Z.inj_lt in Hj.
             rewrite <- Zlength_correct in Hj.
             lia.
          -- intros j Hj.
             exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
             intro Hnth.
             rewrite nth_error_map in Hnth.
             rewrite nth_error_nth' with (d := nil) in Hnth.
             2: {
               pose proof PreH8 as Hwf.
               unfold rows_well_formed_12 in Hwf.
               destruct Hwf as [Hrows _].
               eapply Nat.lt_trans; [exact Hj|].
               apply Nat2Z.inj_lt.
               rewrite Z2Nat.id by lia.
               rewrite <- Zlength_correct.
               lia.
             }
             unfold Znth in Hnth.
             inversion Hnth; subst.
             apply Nat2Z.inj_lt.
             rewrite !Hrow_strlen.
             apply Hfirst.
             apply Nat2Z.inj_lt in Hj.
             lia.
  }
  sep_apply (CharPtrArray2.full_split_to_missing_i
    strings_pre best_idx strings_size_pre rows); try lia.
  Intros row_ptr.
  Exists row_ptr.
  split_pure_spatial.
  - unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    entailer!.
  - entailer!.
Qed.

Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures.
    + exact PreH1.
    + reflexivity.
    + unfold problem_12_spec_none_z, problem_12_spec, rows_to_strings_z_12.
      left.
      split.
      * pose proof PreH4 as Hwf.
        unfold rows_well_formed_12 in Hwf.
        destruct Hwf as [Hlen _].
        rewrite Zlength_correct in Hlen.
        apply length_zero_iff_nil in Hlen.
        subst rows.
        reflexivity.
      * reflexivity.
Qed.
