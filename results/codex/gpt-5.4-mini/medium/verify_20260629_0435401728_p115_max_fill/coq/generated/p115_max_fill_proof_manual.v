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
From SimpleC.EE.CAV.verify_20260629_0435401728_p115_max_fill Require Import p115_max_fill_goal.
From SimpleC.EE.CAV.verify_20260629_0435401728_p115_max_fill Require Import p115_max_fill_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list_scope.
Import naive_C_Rules.
Require Import p115_max_fill.
Local Open Scope sac.

Lemma proof_of_max_fill_safety_wit_6_split_goal_1 : max_fill_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_6_split_goal_2 : max_fill_safety_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_6 : max_fill_safety_wit_6.
Proof.
  pre_process_default; try entailer!.
  assert (Hfirst :
    Forall (fun x : Z => x = 0 \/ x = 1)
      (firstn (Z.to_nat grid_cols_pre) (Znth i rows nil))).
  {
    rewrite Forall_nth.
    intros k d Hk.
    rewrite nth_firstn.
    assert (Hklt : (k < Z.to_nat grid_cols_pre)%nat).
    {
      rewrite length_firstn in Hk.
      eapply Nat.lt_le_trans.
      - exact Hk.
      - assert (Hmin :
          (Nat.min (Z.to_nat grid_cols_pre) (Datatypes.length (Znth i rows nil))
           <= Z.to_nat grid_cols_pre)%nat).
        { apply (Nat.min_glb_l (Z.to_nat grid_cols_pre)
                                (Datatypes.length (Znth i rows nil))
                                (Nat.min (Z.to_nat grid_cols_pre)
                                         (Datatypes.length (Znth i rows nil)))); lia. }
        exact Hmin.
    }
    replace (Nat.ltb k (Z.to_nat grid_cols_pre)) with true
      by (symmetry; apply Nat.ltb_lt; exact Hklt).
    assert (HrowlenZ : (grid_cols_pre = Z.of_nat (Datatypes.length (Znth i rows nil)))%Z).
    {
      pose proof PreH17 as Htmp.
      rewrite Zlength_correct in Htmp.
      symmetry; exact Htmp.
    }
    assert (Hkrow : (k < Datatypes.length (Znth i rows nil))%nat).
    {
      rewrite HrowlenZ in Hklt.
      lia.
    }
    assert (Hnth : nth k (Znth i rows nil) d = nth k (Znth i rows nil) 0).
    { apply nth_indep. exact Hkrow. }
    rewrite Hnth.
    pose proof (PreH14 i (Z.of_nat k)) as Hcell.
    assert (Hi : 0 <= i < grid_rows_pre) by lia.
    assert (Hkz : 0 <= Z.of_nat k < grid_cols_pre).
    {
      split; [lia|].
      apply Nat2Z.inj_lt in Hklt.
      lia.
    }
    specialize (Hcell ltac:(repeat split; lia)).
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    set (cell := Znth (Z.of_nat k) (Znth i rows __default__List_Z) 0) in *.
    assert (Hxbound : 0 <= cell <= 1).
    { exact Hcell. }
    change (cell = 0 \/ cell = 1).
    assert (Hcase : cell = 0 \/ cell = 1) by lia.
    exact Hcase.
  }
  assert (Hsum : 0 <= sum <= grid_cols_pre).
  {
    subst sum.
    unfold row_sum_prefix_z, sum_z.
    assert (Hsum_bnd :
      forall l : list Z,
        Forall (fun x : Z => x = 0 \/ x = 1) l ->
        0 <= sum_z l <= Z.of_nat (length l)).
    {
      intros l Hforall.
      induction Hforall; simpl; lia.
    }
    pose proof (Hsum_bnd (firstn (Z.to_nat grid_cols_pre) (Znth i rows nil)) Hfirst)
      as Hbound.
    destruct Hbound as [Hle0 Hlelen].
    split.
    - exact Hle0.
    - eapply Z.le_trans.
      + exact Hlelen.
      + rewrite <- Nat2Z.inj_le.
        apply firstn_length_le.
  }
  assert (Hcell : 0 <= Znth j (Znth i rows nil) 0 <= 1).
  { apply PreH14; repeat split; lia. }
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try subst sum; try lia; try nia.
Qed.

Lemma proof_of_max_fill_safety_wit_8_split_goal_1 : max_fill_safety_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_8_split_goal_2 : max_fill_safety_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_8 : max_fill_safety_wit_8.
Proof.
  pre_process_default; try entailer!.
  assert (Hfirst :
    Forall (fun x : Z => x = 0 \/ x = 1)
      (firstn (Z.to_nat grid_cols_pre) (Znth i rows nil))).
  {
    rewrite Forall_nth.
    intros k d Hk.
    rewrite nth_firstn.
    assert (Hklt : (k < Z.to_nat grid_cols_pre)%nat).
    {
      rewrite length_firstn in Hk.
      eapply Nat.lt_le_trans.
      - exact Hk.
      - assert (Hmin :
          (Nat.min (Z.to_nat grid_cols_pre) (Datatypes.length (Znth i rows nil))
           <= Z.to_nat grid_cols_pre)%nat).
        { apply (Nat.min_glb_l (Z.to_nat grid_cols_pre)
                                (Datatypes.length (Znth i rows nil))
                                (Nat.min (Z.to_nat grid_cols_pre)
                                         (Datatypes.length (Znth i rows nil)))); lia. }
        exact Hmin.
    }
    replace (Nat.ltb k (Z.to_nat grid_cols_pre)) with true
      by (symmetry; apply Nat.ltb_lt; exact Hklt).
    assert (HrowlenZ : (grid_cols_pre = Z.of_nat (Datatypes.length (Znth i rows nil)))%Z).
    {
      pose proof PreH17 as Htmp.
      rewrite Zlength_correct in Htmp.
      symmetry; exact Htmp.
    }
    assert (Hkrow : (k < Datatypes.length (Znth i rows nil))%nat).
    {
      rewrite HrowlenZ in Hklt.
      lia.
    }
    assert (Hnth : nth k (Znth i rows nil) d = nth k (Znth i rows nil) 0).
    { apply nth_indep. exact Hkrow. }
    rewrite Hnth.
    pose proof (PreH12 i (Z.of_nat k)) as Hcell.
    assert (Hi : 0 <= i < grid_rows_pre) by lia.
    assert (Hkz : 0 <= Z.of_nat k < grid_cols_pre).
    {
      split; [lia|].
      apply Nat2Z.inj_lt in Hklt.
      lia.
    }
    specialize (Hcell ltac:(repeat split; lia)).
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    set (cell := Znth (Z.of_nat k) (Znth i rows __default__List_Z) 0) in *.
    assert (Hxbound : 0 <= cell <= 1).
    { exact Hcell. }
    change (cell = 0 \/ cell = 1).
    assert (Hcase : cell = 0 \/ cell = 1) by lia.
    exact Hcase.
  }
  assert (Hsum : 0 <= sum <= grid_cols_pre).
  {
    subst sum.
    unfold row_sum_prefix_z, sum_z.
    assert (Hsum_bnd :
      forall l : list Z,
        Forall (fun x : Z => x = 0 \/ x = 1) l ->
        0 <= sum_z l <= Z.of_nat (length l)).
    {
      intros l Hforall.
      induction Hforall; simpl; lia.
    }
    pose proof (Hsum_bnd (firstn (Z.to_nat grid_cols_pre) (Znth i rows nil)) Hfirst)
      as Hbound.
    destruct Hbound as [Hle0 Hlelen].
    split.
    - exact Hle0.
    - eapply Z.le_trans.
      + exact Hlelen.
      + rewrite <- Nat2Z.inj_le.
        apply firstn_length_le.
  }
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try subst sum; try lia; try nia.
Qed.

Lemma proof_of_max_fill_safety_wit_9_split_goal_1 : max_fill_safety_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_9_split_goal_2 : max_fill_safety_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_9 : max_fill_safety_wit_9.
Proof.
  pre_process_default; try entailer!.
  assert (Hfirst :
    Forall (fun x : Z => x = 0 \/ x = 1)
      (firstn (Z.to_nat grid_cols_pre) (Znth i rows nil))).
  {
    rewrite Forall_nth.
    intros k d Hk.
    rewrite nth_firstn.
    assert (Hklt : (k < Z.to_nat grid_cols_pre)%nat).
    {
      rewrite length_firstn in Hk.
      eapply Nat.lt_le_trans.
      - exact Hk.
      - assert (Hmin :
          (Nat.min (Z.to_nat grid_cols_pre) (Datatypes.length (Znth i rows nil))
           <= Z.to_nat grid_cols_pre)%nat).
        { apply (Nat.min_glb_l (Z.to_nat grid_cols_pre)
                                (Datatypes.length (Znth i rows nil))
                                (Nat.min (Z.to_nat grid_cols_pre)
                                         (Datatypes.length (Znth i rows nil)))); lia. }
        exact Hmin.
    }
    replace (Nat.ltb k (Z.to_nat grid_cols_pre)) with true
      by (symmetry; apply Nat.ltb_lt; exact Hklt).
    assert (HrowlenZ : (grid_cols_pre = Z.of_nat (Datatypes.length (Znth i rows nil)))%Z).
    {
      pose proof PreH17 as Htmp.
      rewrite Zlength_correct in Htmp.
      symmetry; exact Htmp.
    }
    assert (Hkrow : (k < Datatypes.length (Znth i rows nil))%nat).
    {
      rewrite HrowlenZ in Hklt.
      lia.
    }
    assert (Hnth : nth k (Znth i rows nil) d = nth k (Znth i rows nil) 0).
    { apply nth_indep. exact Hkrow. }
    rewrite Hnth.
    pose proof (PreH12 i (Z.of_nat k)) as Hcell.
    assert (Hi : 0 <= i < grid_rows_pre) by lia.
    assert (Hkz : 0 <= Z.of_nat k < grid_cols_pre).
    {
      split; [lia|].
      apply Nat2Z.inj_lt in Hklt.
      lia.
    }
    specialize (Hcell ltac:(repeat split; lia)).
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    set (cell := Znth (Z.of_nat k) (Znth i rows __default__List_Z) 0) in *.
    assert (Hxbound : 0 <= cell <= 1).
    { exact Hcell. }
    change (cell = 0 \/ cell = 1).
    assert (Hcase : cell = 0 \/ cell = 1) by lia.
    exact Hcase.
  }
  assert (Hsum : 0 <= sum <= grid_cols_pre).
  {
    subst sum.
    unfold row_sum_prefix_z, sum_z.
    assert (Hsum_bnd :
      forall l : list Z,
        Forall (fun x : Z => x = 0 \/ x = 1) l ->
        0 <= sum_z l <= Z.of_nat (length l)).
    {
      intros l Hforall.
      induction Hforall; simpl; lia.
    }
    pose proof (Hsum_bnd (firstn (Z.to_nat grid_cols_pre) (Znth i rows nil)) Hfirst)
      as Hbound.
    destruct Hbound as [Hle0 Hlelen].
    split.
    - exact Hle0.
    - eapply Z.le_trans.
      + exact Hlelen.
      + rewrite <- Nat2Z.inj_le.
        apply firstn_length_le.
  }
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try subst sum; try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_1_split_goal_1 : max_fill_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_1_split_goal_2 : max_fill_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_1 : max_fill_entail_wit_1.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_1 : max_fill_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_2_split_goal_2 : max_fill_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_2_split_goal_spatial : max_fill_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_2 : max_fill_entail_wit_2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i
    grid_pre i grid_rows_pre rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) with
      (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
        (Znth i rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_max_fill_entail_wit_3_split_goal_1 : max_fill_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_3_split_goal_2 : max_fill_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_3 : max_fill_entail_wit_3.
Proof.
  pre_process_default.
  Exists row_ptr_2.
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_1 : max_fill_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_4_split_goal_2 : max_fill_entail_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_4_split_goal_3 : max_fill_entail_wit_4_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_4_split_goal_4 : max_fill_entail_wit_4_split_goal_4.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (PreH12 i j ltac:(repeat split; lia)).
  Exists row_ptr_2.
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_1 : max_fill_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_5_split_goal_2 : max_fill_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_5 : max_fill_entail_wit_5.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i grid_rows_pre row_ptr rows
    (Znth i rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows __default__List_Z))
    (Znth i rows __default__List_Z)) with
    (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_1 : max_fill_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_2 : max_fill_entail_wit_6_1_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_3 : max_fill_entail_wit_6_1_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_1 : max_fill_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_2 : max_fill_entail_wit_6_2_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_spatial : max_fill_entail_wit_6_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_return_wit_1_split_goal_1 : max_fill_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Proof.
  pre_process_default; try entailer!.
  assert (Hi : i = grid_rows_pre) by lia.
  subst i.
  assert (Hrow_nonneg :
    forall row : list Z,
      Forall (fun x : Z => x = 0 \/ x = 1) row ->
      0 <= sum_z row).
  {
    induction row as [|x xs IH]; simpl; intros Hrow.
    - lia.
    - inversion Hrow as [| ? ? Hx Hxs]; subst.
      destruct Hx as [Hx | Hx]; subst; simpl; specialize (IH Hxs); lia.
  }
  assert (Hrow_sum :
    forall row : list Z,
      Forall (fun x : Z => x = 0 \/ x = 1) row ->
      Z.to_nat (sum_z row) = count_water (nat_row_of_z row)).
  {
    induction row as [|x xs IH]; simpl; intros Hrow.
    - reflexivity.
    - inversion Hrow as [| ? ? Hx Hxs]; subst.
      destruct Hx as [Hx | Hx]; subst; simpl.
      + rewrite IH by exact Hxs.
        simpl.
        lia.
      + rewrite IH by exact Hxs.
        simpl.
        lia.
  }
  assert (Hrow_trip :
    forall row : list Z,
      Forall (fun x : Z => x = 0 \/ x = 1) row ->
      Z.to_nat (row_trip_z row capacity_pre) =
      (count_water (nat_row_of_z row) + Z.to_nat capacity_pre - 1) / Z.to_nat capacity_pre).
  {
    intros row Hrow.
    unfold row_trip_z.
    remember (sum_z row) as s eqn:Hs.
    destruct (s =? 0) eqn:Heq.
    - apply Z.eqb_eq in Heq. subst s.
      rewrite Hrow_sum by exact Hrow.
      simpl. lia.
    - apply Z.eqb_neq in Heq.
      assert (0 < s) by (subst s; lia).
      assert (Hs_nat : Z.to_nat s = count_water (nat_row_of_z row)).
      { subst s. apply Hrow_sum. exact Hrow. }
      assert (Hquot_nonneg : 0 <= Z.quot (s - 1) capacity_pre) by
          (apply Z.quot_pos; lia).
      rewrite Z2Nat.inj_add by lia.
      rewrite Z2Nat.inj_quot by lia.
      rewrite Z2Nat.inj_sub by lia.
      rewrite Hs_nat.
      simpl.
      lia.
  }
  assert (Hfold :
    forall rs : list (list Z),
      Z.to_nat (fold_left Z.add (map (fun row => row_trip_z row capacity_pre) rs) 0) =
      fold_left Nat.add
        (map (fun row => Z.to_nat (row_trip_z row capacity_pre)) rs) 0).
  {
    induction rs as [|r rs IH]; simpl.
    - reflexivity.
    - rewrite IH.
      rewrite Z2Nat.inj_add by lia.
      reflexivity.
  }
  assert (Hfull : firstn (Z.to_nat grid_rows_pre) rows = rows).
  {
    rewrite firstn_all2.
    - reflexivity.
    - rewrite Zlength_correct. exact PreH10.
  }
  rewrite Hfull.
  unfold problem_115_spec_z, problem_115_spec, required_trips_impl, nat_grid_of_z.
  simpl.
  rewrite Hfold.
  f_equal.
  apply map_ext_in.
  intros row Hrow_in.
  apply Hrow_trip.
  apply PreH12.
  exact Hrow_in.
Qed.
