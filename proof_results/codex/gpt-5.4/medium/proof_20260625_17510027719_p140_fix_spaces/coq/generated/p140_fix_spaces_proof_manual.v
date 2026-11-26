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
From SimpleC.EE.CAV.proof_20260625_17510027719_p140_fix_spaces Require Import p140_fix_spaces_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p140_fix_spaces.
Local Open Scope sac.

Lemma proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  split_pure_spatial.
  - subst retval_2.
    sep_apply (CharArray.undef_full_to_undef_seg retval (len + 1)).
    rewrite (CharArray.full_empty retval 0).
    cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (&("n") # Int |-> len).
    entailer!.
  - entailer!.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_1 : p140_fix_spaces_entail_wit_2_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out k out_l_2).
    cancel (CharArray.undef_seg out k (len + 1)).
  - entailer!.
    subst out_l_2 spacelen.
    assert (Hx32 : Znth i l 0 = 32).
    { rewrite app_Znth1 in H by lia. exact H. }
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      pose proof (sublist_split 0 (i + 1) i l ltac:(lia) ltac:(lia)) as Hs.
      rewrite (sublist_single 0 i l) in Hs by lia.
      unfold sublist in Hs.
      simpl in Hs.
      exact Hs.
    }
    unfold fix_spaces_prefix, fix_spaces_pending, fix_spaces_state.
    rewrite Hfirstn.
    rewrite fold_left_app.
    simpl.
    rewrite Hx32.
    unfold scan_step.
    rewrite Z.eqb_refl.
    remember (fold_left scan_step (firstn (Z.to_nat i) l) (nil, 0)) as st eqn:Hst.
    destruct st as [out0 pending0].
    symmetry in Hst.
    rewrite Hst.
    reflexivity.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_2 : p140_fix_spaces_entail_wit_2_2.
Proof.
  pre_process.
  Exists (out_l_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (k + 1)
      (app out_l_2
        (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (k + 1) (len + 1)).
  - entailer!.
    assert (Hrange_i : 0 <= Znth i (app l (cons 0 nil)) 0 <= 127).
    { apply H3; lia. }
    rewrite signed_last_nbits_eq by lia.
    subst out_l_2 spacelen.
    unfold fix_spaces_prefix, fix_spaces_pending, fix_spaces_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite H5 in *.
    unfold sublist.
    rewrite firstn_all2 by lia.
    simpl.
    rewrite H3.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_3 : p140_fix_spaces_entail_wit_2_3.
Proof.
  pre_process.
  Exists (out_l_2 ++ 45 :: Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (k + 2)
      (app (app out_l_2 (cons 45 nil))
        (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (k + 2) (len + 1)).
  - entailer!.
    assert (Hrange_i : 0 <= Znth i (app l (cons 0 nil)) 0 <= 127).
    { apply H4; lia. }
    rewrite signed_last_nbits_eq by lia.
    subst out_l_2 spacelen.
    unfold fix_spaces_prefix, fix_spaces_pending, fix_spaces_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite H6 in *.
    unfold sublist.
    rewrite firstn_all2 by lia.
    simpl.
    rewrite H5.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_4 : p140_fix_spaces_entail_wit_2_4.
Proof.
  pre_process.
  Exists (out_l_2 ++ 95 :: 95 :: Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (k + 3)
      (app (app (app out_l_2 (cons 95 nil)) (cons 95 nil))
        (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (k + 3) (len + 1)).
  - entailer!.
    assert (Hrange_i : 0 <= Znth i (app l (cons 0 nil)) 0 <= 127).
    { apply H5; lia. }
    rewrite signed_last_nbits_eq by lia.
    subst out_l_2 spacelen.
    unfold fix_spaces_prefix, fix_spaces_pending, fix_spaces_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite H7 in *.
    unfold sublist.
    rewrite firstn_all2 by lia.
    simpl.
    rewrite H5.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_5 : p140_fix_spaces_entail_wit_2_5.
Proof.
  pre_process.
  Exists (out_l_2 ++ 95 :: Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (k + 2)
      (app (app out_l_2 (cons 95 nil))
        (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (k + 2) (len + 1)).
  - entailer!.
    assert (Hrange_i : 0 <= Znth i (app l (cons 0 nil)) 0 <= 127).
    { apply H4; lia. }
    rewrite signed_last_nbits_eq by lia.
    subst out_l_2 spacelen.
    unfold fix_spaces_prefix, fix_spaces_pending, fix_spaces_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite H6 in *.
    unfold sublist.
    rewrite firstn_all2 by lia.
    simpl.
    rewrite H3.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p140_fix_spaces_return_wit_1 : p140_fix_spaces_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hpending0 : fix_spaces_pending len l = 0) by lia.
  Exists out_l_2, k_3.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (k_3 + 1) (app out_l_2 (cons 0 nil))).
    cancel (CharArray.undef_seg out (k_3 + 1) (len + 1)).
  - entailer!.
    assert (Hlist_ascii : forall zs,
      list_ascii_of_string (string_bridge.string_of_list zs) = map ascii_of zs).
    {
      induction zs as [|z zs IH]; simpl; auto.
      rewrite IH. reflexivity.
    }
    assert (Hstring_bridge : forall zs,
      string_bridge.string_of_list zs = string_of_list_ascii (map ascii_of zs)).
    {
      induction zs as [|z zs IH]; simpl; auto.
      rewrite IH. reflexivity.
    }
    assert (Hflush_map : forall pending,
      0 <= pending ->
      map ascii_of (flush_spaces pending) = flush_spaces_nat (Z.to_nat pending)).
    {
      intros pending Hnonneg.
      unfold flush_spaces.
      destruct (Z.eqb_spec pending 0); subst; simpl; reflexivity.
      destruct (Z.eqb_spec pending 1); subst; simpl; reflexivity.
      destruct (Z.eqb_spec pending 2); subst; simpl; reflexivity.
      remember (Z.to_nat pending) as n eqn:Heqn.
      destruct n as [|[|[|n]]]; simpl.
      - apply Z2Nat.inj_0 in Heqn; lia.
      - lia.
      - lia.
      - reflexivity.
    }
    assert (Hfold_ascii :
      forall xs out pending,
        ascii_range xs ->
        0 <= pending ->
        map ascii_of
          (fst (fold_left scan_step xs (out, pending)) ++
           flush_spaces (snd (fold_left scan_step xs (out, pending)))) =
        map ascii_of out ++ fix_spaces_scan (map ascii_of xs) (Z.to_nat pending)).
    {
      induction xs as [|x xs IH]; intros out pending Hrange Hpending; simpl.
      - rewrite Hflush_map by assumption. reflexivity.
      - assert (Hxrange : 0 <= x <= 127).
        { specialize (Hrange 0). simpl in Hrange. apply Hrange. lia. }
        assert (Hxsrange : ascii_range xs).
        {
          intros j Hj.
          specialize (Hrange (j + 1)).
          simpl in Hrange.
          replace (Znth (j + 1) (x :: xs) 0) with (Znth j xs 0) in Hrange by reflexivity.
          apply Hrange. lia.
        }
        destruct (Z.eqb_spec x 32) as [Hx32|Hx32].
        + subst x. change (ascii_of 32) with space. simpl.
          rewrite IH by assumption.
          lia.
        + assert (Hascii_neq : ascii_of x <> space).
          {
            intro Heq.
            apply (f_equal nat_of_ascii) in Heq.
            unfold ascii_of in Heq.
            rewrite ascii_nat_embedding in Heq by lia.
            change (nat_of_ascii space) with 32%nat in Heq.
            lia.
          }
          destruct (Ascii.ascii_dec (ascii_of x) space); [contradiction|].
          rewrite IH by assumption.
          rewrite Hflush_map by assumption.
          reflexivity.
      }
    subst out_l_2.
    unfold problem_140_spec, fix_spaces_output, fix_spaces_prefix, fix_spaces_pending, fix_spaces_state, fix_spaces.
    rewrite H4.
    rewrite firstn_all2 by lia.
    rewrite Hstring_bridge.
    rewrite Hfold_ascii by (assumption || lia).
    simpl app.
    rewrite Hpending0.
    rewrite app_nil_r.
    rewrite Hlist_ascii.
    reflexivity.
Qed.

Lemma proof_of_p140_fix_spaces_return_wit_2 : p140_fix_spaces_return_wit_2.
Proof. Admitted.

Lemma proof_of_p140_fix_spaces_return_wit_3 : p140_fix_spaces_return_wit_3.
Proof. Admitted.

Lemma proof_of_p140_fix_spaces_return_wit_4 : p140_fix_spaces_return_wit_4.
Proof. Admitted.
