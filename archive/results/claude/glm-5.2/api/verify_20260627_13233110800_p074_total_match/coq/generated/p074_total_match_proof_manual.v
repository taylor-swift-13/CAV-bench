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
From SimpleC.EE.CAV.verify_20260627_13233110800_p074_total_match Require Import p074_total_match_goal.
From SimpleC.EE.CAV.verify_20260627_13233110800_p074_total_match Require Import p074_total_match_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Local Open Scope sac.

Lemma proof_of_total_match_safety_wit_6_split_goal_1 : total_match_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_safety_wit_6_split_goal_2 : total_match_safety_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct PreH8 as [Hlen1 _].
    assert (Hr: retval = row_len_z_74 (Znth i rows1 nil)) by (unfold row_len_z_74; exact PreH1).
    assert (Hk: 0 <= i < Zlength rows1) by (rewrite Hlen1; lia).
    pose proof (total_prefix_state_74_step rows1 i num1 retval PreH11 Hk Hr) as Hstep.
    pose proof (total_prefix_state_74_bound rows1 (i + 1) (num1 + retval) Hstep) as Hbound.
    lia.
  - dump_pre_spatial.
    destruct PreH8 as [Hlen1 _].
    assert (Hr: retval = row_len_z_74 (Znth i rows1 nil)) by (unfold row_len_z_74; exact PreH1).
    assert (Hk: 0 <= i < Zlength rows1) by (rewrite Hlen1; lia).
    pose proof (total_prefix_state_74_step rows1 i num1 retval PreH11 Hk Hr) as Hstep.
    pose proof (total_prefix_state_74_nonneg rows1 (i + 1) (num1 + retval) Hstep) as Hnonneg.
    lia.
Qed.

Lemma proof_of_total_match_safety_wit_9_split_goal_1 : total_match_safety_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_safety_wit_9_split_goal_2 : total_match_safety_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct PreH9 as [Hlen2 _].
    assert (Hr: retval = row_len_z_74 (Znth i rows2 nil)) by (unfold row_len_z_74; exact PreH1).
    assert (Hk: 0 <= i < Zlength rows2) by (rewrite Hlen2; lia).
    pose proof (total_prefix_state_74_step rows2 i num2 retval PreH11 Hk Hr) as Hstep.
    pose proof (total_prefix_state_74_bound rows2 (i + 1) (num2 + retval) Hstep) as Hbound.
    lia.
  - dump_pre_spatial.
    destruct PreH9 as [Hlen2 _].
    assert (Hr: retval = row_len_z_74 (Znth i rows2 nil)) by (unfold row_len_z_74; exact PreH1).
    assert (Hk: 0 <= i < Zlength rows2) by (rewrite Hlen2; lia).
    pose proof (total_prefix_state_74_step rows2 i num2 retval PreH11 Hk Hr) as Hstep.
    pose proof (total_prefix_state_74_nonneg rows2 (i + 1) (num2 + retval) Hstep) as Hnonneg.
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_1_split_goal_1 : total_match_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_1_split_goal_2 : total_match_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_1_split_goal_3 : total_match_entail_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_1_split_goal_4 : total_match_entail_wit_1_split_goal_4.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_1_split_goal_5 : total_match_entail_wit_1_split_goal_5.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  left.
  pre_process_default.
  split_pure_spatial.
  - cancel (CharPtrArray2.full lst1_pre lst1_size_pre rows1).
    cancel (CharPtrArray2.full lst2_pre lst2_size_pre rows2).
  - repeat split_pures.
    all: dump_pre_spatial.
    all: try lia; try assumption; try (apply total_prefix_state_74_initial).
    all: try match goal with
    | H: rows_well_formed_74 ?r ?n |- rows_well_formed_74 ?r ?n => exact H
    | H: rows_well_formed_74 ?r ?n |- 0 <= rows_total_len_z_74 ?r =>
        destruct H as [_ [[_ _] [[Htot _] _]]]; exact Htot
    | H: rows_well_formed_74 ?r ?n |- rows_total_len_z_74 ?r <= INT_MAX =>
        destruct H as [_ [[_ _] [[_ Htot'] _]]]; exact Htot'
    | H: problem_74_pre_z ?r1 ?r2 |- problem_74_pre_z ?r1 ?r2 => exact H
    end.
    all: try lia; try assumption.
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
  left.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst1_pre i lst1_size_pre rows1).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)).
    pose proof (rows_well_formed_74_row rows1 lst1_size_pre i PreH7 ltac:(lia)) as [Hrow [Hvalid [Hlt Hlen]]].
    rewrite Hlen.
    rewrite Hrow at 2.
    entailer!.
    all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_total_match_entail_wit_3_split_goal_1 : total_match_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3_split_goal_2 : total_match_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3_split_goal_spatial : total_match_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      lst1_pre i lst1_size_pre row_ptr rows1 (Znth i rows1 nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) in Hmerge.
    pose proof (rows_well_formed_74_row rows1 lst1_size_pre i PreH8 ltac:(lia)) as [Hrow [Hvalid [Hlt Hlen]]].
    rewrite <- Hlen.
    rewrite <- Hrow.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel (CharPtrArray2.full lst1_pre lst1_size_pre rows1).
  - split_pures.
    + dump_pre_spatial.
      assert (Hr: retval = row_len_z_74 (Znth i rows1 nil)) by (unfold row_len_z_74; exact PreH1).
      destruct PreH8 as [Hlen1 _].
      assert (Hk: 0 <= i < Zlength rows1) by (rewrite Hlen1; lia).
      pose proof (total_prefix_state_74_step rows1 i num1 retval PreH11 Hk Hr) as Hstep.
      exact Hstep.
    + dump_pre_spatial.
      assert (Hr: retval = row_len_z_74 (Znth i rows1 nil)) by (unfold row_len_z_74; exact PreH1).
      pose proof (row_len_z_74_nonneg (Znth i rows1 nil)) as Hnonneg.
      lia.
Qed.

Lemma proof_of_total_match_entail_wit_5_split_goal_1 : total_match_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5_split_goal_2 : total_match_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5_split_goal_3 : total_match_entail_wit_5_split_goal_3.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  left.
  pre_process_default.
  split_pure_spatial.
  - cancel (CharPtrArray2.full lst1_pre lst1_size_pre rows1).
    cancel (CharPtrArray2.full lst2_pre lst2_size_pre rows2).
  - repeat split_pures.
    all: dump_pre_spatial.
    all: try lia; try assumption; try reflexivity.
    all: try match goal with
    | H: rows_well_formed_74 ?r ?n |- rows_well_formed_74 ?r ?n => exact H
    | H: rows_well_formed_74 ?r ?n |- 0 <= rows_total_len_z_74 ?r =>
        destruct H as [_ [[_ _] [[Htot _] _]]]; exact Htot
    | H: rows_well_formed_74 ?r ?n |- rows_total_len_z_74 ?r <= INT_MAX =>
        destruct H as [_ [[_ _] [[_ Htot'] _]]]; exact Htot'
    | H: problem_74_pre_z ?r1 ?r2 |- problem_74_pre_z ?r1 ?r2 => exact H
    end.
    all: try match goal with
    | H: rows_well_formed_74 ?r ?n |- 0 <= ?n =>
        destruct H as [_ [[Hn _] _]]; exact Hn
    end.
    all: try match goal with
    | H: ?x = 0 |- total_prefix_state_74 ?r 0 ?x =>
        subst x; apply total_prefix_state_74_initial
    end.
    all: try match goal with
    | Hwf: rows_well_formed_74 ?r ?n, Htp: total_prefix_state_74 ?r ?i ?num, Hi: ?n <= ?i
      |- ?num = rows_total_len_z_74 ?r =>
      destruct Hwf as [Hlen _];
      pose proof (total_prefix_state_74_full r n num Hlen Htp) as Heq;
      exact Heq
    end.
    all: try (destruct PreH7 as [Hlen1 _];
              assert (Hi: i = lst1_size_pre) by lia;
              rewrite Hi in PreH10;
              pose proof (total_prefix_state_74_full rows1 lst1_size_pre num1 Hlen1 PreH10) as Heq;
              exact Heq).
    all: try lia; try assumption.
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
  left.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst2_pre i lst2_size_pre rows2).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)).
    pose proof (rows_well_formed_74_row rows2 lst2_size_pre i PreH8 ltac:(lia)) as [Hrow [Hvalid [Hlt Hlen]]].
    rewrite Hlen.
    rewrite Hrow at 2.
    entailer!.
    all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_total_match_entail_wit_7_split_goal_1 : total_match_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_7_split_goal_2 : total_match_entail_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_7_split_goal_spatial : total_match_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      lst2_pre i lst2_size_pre row_ptr rows2 (Znth i rows2 nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) in Hmerge.
    pose proof (rows_well_formed_74_row rows2 lst2_size_pre i PreH9 ltac:(lia)) as [Hrow [Hvalid [Hlt Hlen]]].
    rewrite <- Hlen.
    rewrite <- Hrow.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel (CharPtrArray2.full lst2_pre lst2_size_pre rows2).
  - split_pures.
    + dump_pre_spatial.
      assert (Hr: retval = row_len_z_74 (Znth i rows2 nil)) by (unfold row_len_z_74; exact PreH1).
      destruct PreH9 as [Hlen2 _].
      assert (Hk: 0 <= i < Zlength rows2) by (rewrite Hlen2; lia).
      pose proof (total_prefix_state_74_step rows2 i num2 retval PreH11 Hk Hr) as Hstep.
      exact Hstep.
    + dump_pre_spatial.
      assert (Hr: retval = row_len_z_74 (Znth i rows2 nil)) by (unfold row_len_z_74; exact PreH1).
      pose proof (row_len_z_74_nonneg (Znth i rows2 nil)) as Hnonneg.
      lia.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  pre_process_default.
  Left.
  Exists lst1_pre rows1 lst1_size_pre.
  destruct PreH10 as [Hlen2 _].
  assert (Hi: i = lst2_size_pre) by lia.
  rewrite Hi in PreH12.
  pose proof (total_prefix_state_74_full rows2 lst2_size_pre num2 Hlen2 PreH12) as Hnum2.
  destruct PreH9 as [_ [Hn1 _]].
  split_pure_spatial.
  - entailer!.
  - repeat split_pures.
    all: dump_pre_spatial.
    all: try lia; try assumption; try reflexivity.
    all: try match goal with
    | |- problem_74_spec_z ?r1 ?r2 ?r1 =>
        apply problem_74_spec_z_rows1; lia
    end.
    all: try lia; try assumption; try reflexivity; try exact Hn1.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  pre_process_default.
  Right.
  Exists lst2_pre rows2 lst2_size_pre.
  destruct PreH10 as [Hlen2 [[Hn2a Hn2b] _]].
  assert (Hi: i = lst2_size_pre) by lia.
  rewrite Hi in PreH12.
  pose proof (total_prefix_state_74_full rows2 lst2_size_pre num2 Hlen2 PreH12) as Hnum2.
  split_pure_spatial.
  - entailer!.
  - repeat split_pures.
    all: dump_pre_spatial.
    all: try lia; try assumption; try reflexivity.
    all: try match goal with
    | |- problem_74_spec_z ?r1 ?r2 ?r2 =>
        apply problem_74_spec_z_rows2; lia
    end.
    all: try lia; try assumption; try reflexivity; try exact Hn2a; try exact Hn2b.
Qed.

