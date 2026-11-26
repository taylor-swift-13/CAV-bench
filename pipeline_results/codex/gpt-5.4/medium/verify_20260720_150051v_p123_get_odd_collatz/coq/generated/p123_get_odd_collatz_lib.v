Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Sorting.Permutation.
Require Import Coq.micromega.Lia.
Require Import p123_get_odd_collatz.

Import ListNotations.
Open Scope Z_scope.

Definition CollatzLoopInv (n0 n : Z) (acc : list Z) : Prop :=
  exists prefix trace,
    CollatzTrace n0 (prefix ++ trace) /\
    Forall collatz_step_safe trace /\
    CollatzTrace n trace /\
    acc = 1 :: odd_members prefix /\
    0 < n /\
    (Z.odd n <> true \/ n <= 715827882) /\
    zlength acc <= 1024.

Lemma odd_members_app_odd :
  forall prefix n,
    Z.odd n = true ->
    odd_members (prefix ++ [n]) = odd_members prefix ++ [n].
Proof.
  intros prefix n Hodd.
  unfold odd_members.
  rewrite filter_app.
  simpl.
  rewrite Hodd.
  reflexivity.
Qed.

Lemma odd_members_app_even :
  forall prefix n,
    Z.odd n <> true ->
    odd_members (prefix ++ [n]) = odd_members prefix.
Proof.
  intros prefix n Hodd.
  unfold odd_members.
  rewrite filter_app.
  simpl.
  destruct (Z.odd n) eqn:Hz.
  - contradiction.
  - now rewrite app_nil_r.
Qed.

Lemma collatz_trace_one_inv :
  forall trace,
    CollatzTrace 1 trace ->
    trace = [1].
Proof.
  intros trace H.
  inversion H; subst; auto; lia.
Qed.

Lemma collatz_trace_safe_head :
  forall n trace,
    CollatzTrace n trace ->
    Forall collatz_step_safe trace ->
    collatz_step_safe n.
Proof.
  intros n trace Htrace Hsafe.
  inversion Htrace; subst; inversion Hsafe; subst; assumption.
Qed.

Lemma collatz_loop_inv_init :
  forall n,
    p123_get_odd_collatz_pre n ->
    CollatzLoopInv n n [1].
Proof.
  intros n [trace [Htrace [Hsafe Hbound]]].
  exists [], trace.
  split.
  - simpl. exact Htrace.
  - split.
    + exact Hsafe.
    + split.
      * exact Htrace.
      * split.
        { reflexivity. }
        split.
        { destruct (collatz_trace_safe_head _ _ Htrace Hsafe) as [Hpos _].
          exact Hpos. }
        split.
        { destruct (collatz_trace_safe_head _ _ Htrace Hsafe) as [_ Hodd_bound].
          destruct (Z.odd n) eqn:Hodd.
          - right. apply Hodd_bound. reflexivity.
          - left. discriminate. }
        { change (1 <= 1024). lia. }
Qed.

Lemma collatz_loop_inv_even :
  forall n0 n acc,
    n <> 1 ->
    Z.odd n <> true ->
    CollatzLoopInv n0 n acc ->
    CollatzLoopInv n0 (n / 2) acc.
Proof.
  intros n0 n acc Hneq Hodd Hinv.
  destruct Hinv as [prefix [trace [Hfull [Hsafe [Htrace [Hacc [Hpos [Hcur_safe Hlen]]]]]]]].
  set (Hacc0 := Hacc).
  set (Hlen0 := Hlen).
  inversion Htrace as [|x y tl Hgt Hstep Htl]; subst.
  - contradiction.
  - inversion Hsafe as [|h hs Hsafe_n Hsafe_tl]; subst.
    destruct Hstep as [[Heven Hy] | [Hodd' Hy]].
    2: contradiction.
    subst y.
    exists (prefix ++ [n]), tl.
    split.
    + simpl. rewrite <- app_assoc. simpl. exact Hfull.
    + split.
      * exact Hsafe_tl.
      * split.
        { exact Htl. }
        split.
        { rewrite odd_members_app_even by exact Hodd. exact Hacc0. }
        split.
        { destruct (collatz_trace_safe_head _ _ Htl Hsafe_tl) as [Hypos _].
          exact Hypos. }
        split.
        { destruct (collatz_trace_safe_head _ _ Htl Hsafe_tl) as [_ Hybound].
          destruct (Z.odd (n / 2)) eqn:Hodd_half.
          - right. apply Hybound. reflexivity.
          - left. discriminate. }
        { exact Hlen0. }
Qed.

Lemma collatz_loop_inv_odd :
  forall n0 n acc,
    n <> 1 ->
    Z.odd n = true ->
    CollatzLoopInv n0 n acc ->
    CollatzLoopInv n0 (3 * n + 1) (acc ++ [n]).
Proof.
  intros n0 n acc Hneq Hodd Hinv.
  destruct Hinv as [prefix [trace [Hfull [Hsafe [Htrace [Hacc [Hpos [Hcur_safe Hlen]]]]]]]].
  set (Hacc0 := Hacc).
  set (Hlen0 := Hlen).
  inversion Htrace as [|x y tl Hgt Hstep Htl]; subst.
  - contradiction.
  - inversion Hsafe as [|h hs Hsafe_n Hsafe_tl]; subst.
    destruct Hstep as [[Heven Hy] | [Hodd' Hy]].
    + apply Z.even_spec in Heven.
      apply Z.odd_spec in Hodd.
      destruct Heven as [k1 Hk1].
      destruct Hodd as [k2 Hk2].
      lia.
    + subst y.
      exists (prefix ++ [n]), tl.
      split.
      { simpl. rewrite <- app_assoc. simpl. exact Hfull. }
      { split.
        { exact Hsafe_tl. }
        { split.
          { exact Htl. }
          { split.
            { rewrite Hacc0.
              rewrite odd_members_app_odd by exact Hodd.
              now rewrite app_assoc. }
            { split.
              { lia. }
              { split.
                { left.
                  intro Hcontra.
                  apply Z.odd_spec in Hodd.
                  apply Z.odd_spec in Hcontra.
                  destruct Hodd as [k1 Hk1].
                  destruct Hcontra as [k2 Hk2].
                  lia. }
                { rewrite app_length. simpl.
                  rewrite Hacc0 in Hlen0.
                  simpl in Hlen0.
                  lia. } } } } } }
Qed.

Lemma sort_int_array_spec_perm :
  forall l1 l2 size out_l,
    zlength l1 = size ->
    zlength l2 = size ->
    Permutation l1 l2 ->
    sort_int_array_spec l1 size 1 out_l ->
    sort_int_array_spec l2 size 1 out_l.
Proof.
  intros l1 l2 size out_l Hl1 Hl2 Hperm [Hlen [Hsuf [Hperm_out Hord]]].
  repeat split.
  - exact Hlen.
  - rewrite Hl2, Hlen. reflexivity.
  - eapply Permutation_trans.
    + exact Hperm_out.
    + exact Hperm.
  - exact Hord.
Qed.

Lemma collatz_loop_inv_return :
  forall n0 acc out_l,
    CollatzLoopInv n0 1 acc ->
    sort_int_array_spec acc (zlength acc) 1 out_l ->
    p123_get_odd_collatz_spec n0 out_l.
Proof.
  intros n0 acc out_l Hinv Hsort.
  destruct Hinv as [prefix [trace [Hfull [_ [Htrace [Hacc [_ [_ _]]]]]]]].
  assert (trace = [1]) by (eapply collatz_trace_one_inv; eauto).
  subst trace.
  exists (prefix ++ [1]).
  split.
  - exact Hfull.
  - rewrite Hacc in Hsort.
    assert (Hperm :
      Permutation (1 :: odd_members prefix) (odd_members (prefix ++ [1]))).
    {
      rewrite odd_members_app_odd by reflexivity.
      simpl.
      apply Permutation_sym.
      apply Permutation_middle.
    }
    eapply sort_int_array_spec_perm.
    + reflexivity.
    + rewrite odd_members_app_odd by reflexivity.
      rewrite app_length. simpl. rewrite Hacc. simpl. lia.
    + exact Hperm.
    + exact Hsort.
Qed.
