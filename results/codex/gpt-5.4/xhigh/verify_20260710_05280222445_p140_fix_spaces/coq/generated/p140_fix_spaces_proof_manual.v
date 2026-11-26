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
From SimpleC.EE.CAV.verify_20260710_05280222445_p140_fix_spaces Require Import p140_fix_spaces_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p140_fix_spaces_safety_wit_18 : p140_fix_spaces_safety_wit_18.
Proof.
  pre_process.
  assert (Hflush_len_le : forall p, 0 <= p -> Zlength (p140_fix_spaces.flush_spaces p) <= p).
  {
    intros p Hp.
    unfold p140_fix_spaces.flush_spaces.
    destruct (Z.eqb_spec p 0); subst.
    - rewrite Zlength_nil. lia.
    - destruct (Z.eqb_spec p 1); subst.
      + rewrite Zlength_cons, Zlength_nil. lia.
      + destruct (Z.eqb_spec p 2); subst.
        * repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
        * rewrite Zlength_cons, Zlength_nil. lia.
  }
  assert (Hfold_bound : forall xs0 out0 pending0,
    0 <= pending0 ->
    Zlength (fst (fold_left p140_fix_spaces.scan_step xs0 (out0, pending0))) +
    snd (fold_left p140_fix_spaces.scan_step xs0 (out0, pending0)) <=
    Zlength out0 + pending0 + Zlength xs0).
  {
    induction xs0 as [|a xs0 IH]; intros out0 pending0 Hpending.
    - simpl. rewrite Zlength_nil. lia.
    - simpl.
      unfold p140_fix_spaces.scan_step.
      destruct (Z.eqb_spec a 32) as [Ha | Ha].
      + pose proof (IH out0 (pending0 + 1) ltac:(lia)) as IH1.
        rewrite Zlength_cons.
        replace (Zlength out0 + pending0 + Z.succ (Zlength xs0))
          with (Zlength out0 + (pending0 + 1) + Zlength xs0) by lia.
        exact IH1.
      + pose proof (IH (out0 ++ p140_fix_spaces.flush_spaces pending0 ++ a :: nil) 0 ltac:(lia)) as IH1.
        repeat rewrite Zlength_app in IH1.
        repeat rewrite Zlength_cons in IH1.
        rewrite Zlength_nil in IH1.
        rewrite Zlength_cons.
        assert (Hflush : Zlength (p140_fix_spaces.flush_spaces pending0) <= pending0).
        { apply Hflush_len_le; lia. }
        eapply Z.le_trans.
        * exact IH1.
        * lia.
  }
  assert (Hstate_bound : forall i s,
    0 <= i ->
    Zlength (p140_fix_spaces.fix_spaces_prefix i s) +
    p140_fix_spaces.fix_spaces_pending i s <= i).
  {
    intros i0 s Hi.
    unfold p140_fix_spaces.fix_spaces_prefix, p140_fix_spaces.fix_spaces_pending, p140_fix_spaces.fix_spaces_state.
    pose proof (Hfold_bound (firstn (Z.to_nat i0) s) nil 0 ltac:(lia)) as Hbound.
    simpl in Hbound.
    assert (Hfirstn : Zlength (firstn (Z.to_nat i0) s) <= i0).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  sep_apply_l_atomic (store_int_range (&( "n" )) len).
  Intros_p Hlen_range.
  change Int.max_signed with 2147483647 in Hlen_range.
  change Int.min_signed with (-2147483648) in Hlen_range.
  assert (Hk2_i : k + 2 <= i).
  {
    pose proof (Hstate_bound i l H4) as Hstate.
    rewrite <- H10, <- H11, H1 in Hstate.
    exact Hstate.
  }
  destruct Hlen_range as [_ Hlen_hi].
  split_pures; entailer!.
Qed.

Lemma proof_of_p140_fix_spaces_safety_wit_31 : p140_fix_spaces_safety_wit_31.
Proof.
  pre_process.
  assert (Hflush_len_le : forall p, 0 <= p -> Zlength (p140_fix_spaces.flush_spaces p) <= p).
  {
    intros p Hp.
    unfold p140_fix_spaces.flush_spaces.
    destruct (Z.eqb_spec p 0); subst.
    - rewrite Zlength_nil. lia.
    - destruct (Z.eqb_spec p 1); subst.
      + rewrite Zlength_cons, Zlength_nil. lia.
      + destruct (Z.eqb_spec p 2); subst.
        * repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
        * rewrite Zlength_cons, Zlength_nil. lia.
  }
  assert (Hfold_bound : forall xs0 out0 pending0,
    0 <= pending0 ->
    Zlength (fst (fold_left p140_fix_spaces.scan_step xs0 (out0, pending0))) +
    snd (fold_left p140_fix_spaces.scan_step xs0 (out0, pending0)) <=
    Zlength out0 + pending0 + Zlength xs0).
  {
    induction xs0 as [|a xs0 IH]; intros out0 pending0 Hpending.
    - simpl. rewrite Zlength_nil. lia.
    - simpl.
      unfold p140_fix_spaces.scan_step.
      destruct (Z.eqb_spec a 32) as [Ha | Ha].
      + pose proof (IH out0 (pending0 + 1) ltac:(lia)) as IH1.
        rewrite Zlength_cons.
        replace (Zlength out0 + pending0 + Z.succ (Zlength xs0))
          with (Zlength out0 + (pending0 + 1) + Zlength xs0) by lia.
        exact IH1.
      + pose proof (IH (out0 ++ p140_fix_spaces.flush_spaces pending0 ++ a :: nil) 0 ltac:(lia)) as IH1.
        repeat rewrite Zlength_app in IH1.
        repeat rewrite Zlength_cons in IH1.
        rewrite Zlength_nil in IH1.
        rewrite Zlength_cons.
        assert (Hflush : Zlength (p140_fix_spaces.flush_spaces pending0) <= pending0).
        { apply Hflush_len_le; lia. }
        eapply Z.le_trans.
        * exact IH1.
        * lia.
  }
  assert (Hstate_bound : forall i s,
    0 <= i ->
    Zlength (p140_fix_spaces.fix_spaces_prefix i s) +
    p140_fix_spaces.fix_spaces_pending i s <= i).
  {
    intros i0 s Hi.
    unfold p140_fix_spaces.fix_spaces_prefix, p140_fix_spaces.fix_spaces_pending, p140_fix_spaces.fix_spaces_state.
    pose proof (Hfold_bound (firstn (Z.to_nat i0) s) nil 0 ltac:(lia)) as Hbound.
    simpl in Hbound.
    assert (Hfirstn : Zlength (firstn (Z.to_nat i0) s) <= i0).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  sep_apply_l_atomic (store_int_range (&( "n" )) len).
  Intros_p Hlen_range.
  change Int.max_signed with 2147483647 in Hlen_range.
  change Int.min_signed with (-2147483648) in Hlen_range.
  assert (Hk1_len : k + 1 <= len).
  {
    pose proof (Hstate_bound len l ltac:(lia)) as Hstate.
    rewrite <- H6, <- H7, H0 in Hstate.
    exact Hstate.
  }
  destruct Hlen_range as [_ Hlen_hi].
  split_pures; entailer!.
Qed.

Lemma proof_of_p140_fix_spaces_safety_wit_35 : p140_fix_spaces_safety_wit_35.
Proof.
  pre_process.
  assert (Hflush_len_le : forall p, 0 <= p -> Zlength (p140_fix_spaces.flush_spaces p) <= p).
  {
    intros p Hp.
    unfold p140_fix_spaces.flush_spaces.
    destruct (Z.eqb_spec p 0); subst.
    - rewrite Zlength_nil. lia.
    - destruct (Z.eqb_spec p 1); subst.
      + rewrite Zlength_cons, Zlength_nil. lia.
      + destruct (Z.eqb_spec p 2); subst.
        * repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
        * rewrite Zlength_cons, Zlength_nil. lia.
  }
  assert (Hfold_bound : forall xs0 out0 pending0,
    0 <= pending0 ->
    Zlength (fst (fold_left p140_fix_spaces.scan_step xs0 (out0, pending0))) +
    snd (fold_left p140_fix_spaces.scan_step xs0 (out0, pending0)) <=
    Zlength out0 + pending0 + Zlength xs0).
  {
    induction xs0 as [|a xs0 IH]; intros out0 pending0 Hpending.
    - simpl. rewrite Zlength_nil. lia.
    - simpl.
      unfold p140_fix_spaces.scan_step.
      destruct (Z.eqb_spec a 32) as [Ha | Ha].
      + pose proof (IH out0 (pending0 + 1) ltac:(lia)) as IH1.
        rewrite Zlength_cons.
        replace (Zlength out0 + pending0 + Z.succ (Zlength xs0))
          with (Zlength out0 + (pending0 + 1) + Zlength xs0) by lia.
        exact IH1.
      + pose proof (IH (out0 ++ p140_fix_spaces.flush_spaces pending0 ++ a :: nil) 0 ltac:(lia)) as IH1.
        repeat rewrite Zlength_app in IH1.
        repeat rewrite Zlength_cons in IH1.
        rewrite Zlength_nil in IH1.
        rewrite Zlength_cons.
        assert (Hflush : Zlength (p140_fix_spaces.flush_spaces pending0) <= pending0).
        { apply Hflush_len_le; lia. }
        eapply Z.le_trans.
        * exact IH1.
        * lia.
  }
  assert (Hstate_bound : forall i s,
    0 <= i ->
    Zlength (p140_fix_spaces.fix_spaces_prefix i s) +
    p140_fix_spaces.fix_spaces_pending i s <= i).
  {
    intros i0 s Hi.
    unfold p140_fix_spaces.fix_spaces_prefix, p140_fix_spaces.fix_spaces_pending, p140_fix_spaces.fix_spaces_state.
    pose proof (Hfold_bound (firstn (Z.to_nat i0) s) nil 0 ltac:(lia)) as Hbound.
    simpl in Hbound.
    assert (Hfirstn : Zlength (firstn (Z.to_nat i0) s) <= i0).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  sep_apply_l_atomic (store_int_range (&( "n" )) len).
  Intros_p Hlen_range.
  change Int.max_signed with 2147483647 in Hlen_range.
  change Int.min_signed with (-2147483648) in Hlen_range.
  assert (Hk2_len : k + 2 <= len).
  {
    pose proof (Hstate_bound len l ltac:(lia)) as Hstate.
    rewrite <- H7, <- H8, H0 in Hstate.
    exact Hstate.
  }
  destruct Hlen_range as [_ Hlen_hi].
  split_pures; entailer!.
Qed.

Lemma proof_of_p140_fix_spaces_safety_wit_42 : p140_fix_spaces_safety_wit_42.
Proof.
  pre_process.
  assert (Hflush_len_le : forall p, 0 <= p -> Zlength (p140_fix_spaces.flush_spaces p) <= p).
  {
    intros p Hp.
    unfold p140_fix_spaces.flush_spaces.
    destruct (Z.eqb_spec p 0); subst.
    - rewrite Zlength_nil. lia.
    - destruct (Z.eqb_spec p 1); subst.
      + rewrite Zlength_cons, Zlength_nil. lia.
      + destruct (Z.eqb_spec p 2); subst.
        * repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
        * rewrite Zlength_cons, Zlength_nil. lia.
  }
  assert (Hfold_bound : forall xs0 out0 pending0,
    0 <= pending0 ->
    Zlength (fst (fold_left p140_fix_spaces.scan_step xs0 (out0, pending0))) +
    snd (fold_left p140_fix_spaces.scan_step xs0 (out0, pending0)) <=
    Zlength out0 + pending0 + Zlength xs0).
  {
    induction xs0 as [|a xs0 IH]; intros out0 pending0 Hpending.
    - simpl. rewrite Zlength_nil. lia.
    - simpl.
      unfold p140_fix_spaces.scan_step.
      destruct (Z.eqb_spec a 32) as [Ha | Ha].
      + pose proof (IH out0 (pending0 + 1) ltac:(lia)) as IH1.
        rewrite Zlength_cons.
        replace (Zlength out0 + pending0 + Z.succ (Zlength xs0))
          with (Zlength out0 + (pending0 + 1) + Zlength xs0) by lia.
        exact IH1.
      + pose proof (IH (out0 ++ p140_fix_spaces.flush_spaces pending0 ++ a :: nil) 0 ltac:(lia)) as IH1.
        repeat rewrite Zlength_app in IH1.
        repeat rewrite Zlength_cons in IH1.
        rewrite Zlength_nil in IH1.
        rewrite Zlength_cons.
        assert (Hflush : Zlength (p140_fix_spaces.flush_spaces pending0) <= pending0).
        { apply Hflush_len_le; lia. }
        eapply Z.le_trans.
        * exact IH1.
        * lia.
  }
  assert (Hstate_bound : forall i s,
    0 <= i ->
    Zlength (p140_fix_spaces.fix_spaces_prefix i s) +
    p140_fix_spaces.fix_spaces_pending i s <= i).
  {
    intros i0 s Hi.
    unfold p140_fix_spaces.fix_spaces_prefix, p140_fix_spaces.fix_spaces_pending, p140_fix_spaces.fix_spaces_state.
    pose proof (Hfold_bound (firstn (Z.to_nat i0) s) nil 0 ltac:(lia)) as Hbound.
    simpl in Hbound.
    assert (Hfirstn : Zlength (firstn (Z.to_nat i0) s) <= i0).
    { rewrite Zlength_correct. rewrite length_firstn. lia. }
    lia.
  }
  sep_apply_l_atomic (store_int_range (&( "n" )) len).
  Intros_p Hlen_range.
  change Int.max_signed with 2147483647 in Hlen_range.
  change Int.min_signed with (-2147483648) in Hlen_range.
  assert (Hk1_len : k + 1 <= len).
  {
    pose proof (Hstate_bound len l ltac:(lia)) as Hstate.
    rewrite <- H8, <- H9 in Hstate.
    lia.
  }
  destruct Hlen_range as [_ Hlen_hi].
  split_pures; entailer!.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
    unfold p140_fix_spaces.fix_spaces_prefix, p140_fix_spaces.fix_spaces_state.
    sep_apply (CharArray.undef_full_to_undef_seg retval (len + 1)).
    cbn.
    entailer!.
  - split_pures; try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      unfold p140_fix_spaces.fix_spaces_prefix, p140_fix_spaces.fix_spaces_state.
      reflexivity.
    + dump_pre_spatial.
      unfold p140_fix_spaces.fix_spaces_pending, p140_fix_spaces.fix_spaces_state.
      reflexivity.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2 : p140_fix_spaces_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    entailer!.
  - split_pures; try (dump_pre_spatial; lia); try assumption.
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) by exact Hi_range.
      reflexivity.
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) by exact Hi_range.
      lia.
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) by exact Hi_range.
      lia.
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) by exact Hi_range.
      lia.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_3 : p140_fix_spaces_entail_wit_3.
Proof.
  pre_process.
  subst c.
  assert (Hi_range : 0 <= i < Zlength l).
  { dump_pre_spatial. lia. }
  assert (Hprefix :
    p140_fix_spaces.fix_spaces_prefix (i + 1) l =
    p140_fix_spaces.fix_spaces_prefix i l).
  {
    unfold p140_fix_spaces.fix_spaces_prefix, p140_fix_spaces.fix_spaces_state.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by exact Hi_range.
    rewrite fold_left_app.
    simpl.
    unfold p140_fix_spaces.scan_step.
    rewrite <- H8.
    rewrite Z.eqb_refl.
    reflexivity.
  }
  assert (Hpending :
    p140_fix_spaces.fix_spaces_pending (i + 1) l = spacelen + 1).
  {
    unfold p140_fix_spaces.fix_spaces_pending, p140_fix_spaces.fix_spaces_state.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by exact Hi_range.
    rewrite fold_left_app.
    simpl.
    unfold p140_fix_spaces.scan_step.
    rewrite <- H8.
    rewrite Z.eqb_refl.
    rewrite <- H7.
    reflexivity.
  }
  rewrite Hprefix, Hpending.
  split_pure_spatial.
  - entailer!.
  - split_pures; try (dump_pre_spatial; lia); try assumption.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_7 : p140_fix_spaces_entail_wit_7.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  entailer!.
Qed.
