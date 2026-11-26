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
From SimpleC.EE.CAV.proof_20260626_03335911669_p086_anti_shuffle Require Import p086_anti_shuffle_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p086_anti_shuffle.
Local Open Scope sac.

Lemma proof_of_p086_anti_shuffle_entail_wit_1 : p086_anti_shuffle_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  rewrite (CharArray.full_empty retval_2 0).
  rewrite (CharArray.full_empty retval_3 0).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_2 (len + 1)).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_3 (len + 1)).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval_2 0 (len + 1)).
    cancel (CharArray.undef_seg retval_3 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n"))) # Int |-> len).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold anti_out_prefix. simpl. reflexivity.
    + unfold anti_cur_prefix. simpl. reflexivity.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hc : Znth i (app l (cons 0 nil)) 0 <> 32).
  { exact H0. }
  assert (Hstep : Z.to_nat (i + 1) = S (Z.to_nat i)).
  {
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
    reflexivity.
  }
  assert (Hout :
    anti_out_prefix (i + 1) l = anti_out_prefix i l).
  {
    unfold anti_out_prefix at 1 2.
    rewrite Hstep.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hst.
    rewrite Hst.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    simpl.
    unfold anti_step_state, is_space.
    destruct (Z.eqb_spec (Znth i (app l (cons 0 nil)) 0) 32).
    - contradiction.
    - reflexivity.
  }
  assert (Hcur :
    anti_cur_prefix (i + 1) l =
    app (anti_cur_prefix i l) (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  {
    unfold anti_cur_prefix at 1 2.
    rewrite Hstep.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hst.
    rewrite Hst.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    simpl.
    unfold anti_step_state, is_space.
    destruct (Z.eqb_spec (Znth i (app l (cons 0 nil)) 0) 32).
    - contradiction.
    - reflexivity.
  }
  rewrite Hout, Hcur.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out out_len (anti_out_prefix i l)).
    cancel (CharArray.undef_seg out out_len cap).
    cancel (CharArray.full cur (cur_len + 1)
      (app (anti_cur_prefix i l) (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg cur (cur_len + 1) cap).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hinsert_len : forall c xs, Zlength (insert_char c xs) = Zlength xs + 1).
  {
    intros c xs.
    induction xs as [|a xs IH]; simpl; lia.
  }
  assert (Hsort_len : forall xs, Zlength (sort_chars xs) = Zlength xs).
  {
    intro xs.
    unfold sort_chars.
    rewrite Zlength_rev.
    induction (rev xs) as [|a ys IH]; simpl; [reflexivity |].
    rewrite Hinsert_len, IH.
    lia.
  }
  assert (Hc : Znth i (app l (cons 0 nil)) 0 = 32).
  { exact H0. }
  assert (Hstep : Z.to_nat (i + 1) = S (Z.to_nat i)).
  {
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
    reflexivity.
  }
  assert (Hout :
    anti_out_prefix (i + 1) l =
    app (app (anti_out_prefix i l) (sort_chars (anti_cur_prefix i l))) (cons 32 nil)).
  {
    unfold anti_out_prefix at 1 2.
    unfold anti_cur_prefix at 2.
    rewrite Hstep.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hst.
    rewrite Hst.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    simpl.
    unfold anti_step_state, is_space.
    destruct (Z.eqb_spec (Znth i (app l (cons 0 nil)) 0) 32).
    - reflexivity.
    - contradiction.
  }
  assert (Hcur : anti_cur_prefix (i + 1) l = nil).
  {
    unfold anti_cur_prefix at 1 2.
    rewrite Hstep.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hst.
    rewrite Hst.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    simpl.
    unfold anti_step_state, is_space.
    destruct (Z.eqb_spec (Znth i (app l (cons 0 nil)) 0) 32).
    - reflexivity.
    - contradiction.
  }
  rewrite Hout, Hcur.
  rewrite (CharArray.full_empty cur 0).
  sep_apply_l_atomic (CharArray.seg_to_undef_seg cur 0 cur_len (sort_chars (anti_cur_prefix i l)));
  sep_apply_l_atomic (CharArray.undef_seg_merge_to_undef_seg cur 0 cur_len cap);
  [dump_pre_spatial; lia | split_pure_spatial].
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out
      ((out_len + cur_len) + 1)
      (app (app (anti_out_prefix i l) (sort_chars (anti_cur_prefix i l))) (cons 32 nil))).
    cancel (CharArray.undef_seg out ((out_len + cur_len) + 1) cap).
    cancel (CharArray.undef_seg cur 0 cap).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app, Zlength_app.
      simpl.
      rewrite Hsort_len.
      lia.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_3 : p086_anti_shuffle_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hinsert_len : forall c xs, Zlength (insert_char c xs) = Zlength xs + 1).
  {
    intros c xs.
    induction xs as [|a xs IH]; simpl; lia.
  }
  assert (Hsort_len : forall xs, Zlength (sort_chars xs) = Zlength xs).
  {
    intro xs.
    unfold sort_chars.
    rewrite Zlength_rev.
    induction (rev xs) as [|a ys IH]; simpl; [reflexivity |].
    rewrite Hinsert_len, IH.
    lia.
  }
  assert (Hstring_app : forall xs ys,
    string_of_list (xs ++ ys) = (string_of_list xs ++ string_of_list ys)%string).
  {
    intros xs ys.
    induction xs as [|a xs IH]; simpl; [reflexivity |].
    rewrite IH.
    reflexivity.
  }
  assert (Hinsert_string : forall c xs,
    string_of_list (insert_char c xs) =
    insert_char_nat (ascii_of c) (string_of_list xs)).
  {
    intros c xs.
    induction xs as [|a xs IH]; simpl; [reflexivity |].
    rewrite IH.
    unfold ascii_le.
    destruct (Nat.leb (nat_of_ascii (ascii_of c)) (nat_of_ascii (ascii_of a)));
      reflexivity.
  }
  assert (Hsort_string_forward : forall xs,
    string_of_list (sort_chars_forward xs) = sort_chars_nat (string_of_list xs)).
  {
    induction xs as [|a xs IH]; simpl; [reflexivity |].
    rewrite Hinsert_string, IH.
    reflexivity.
  }
  assert (Hsort_string : forall xs,
    string_of_list (sort_chars xs) = sort_chars_nat (string_of_list (rev xs))).
  {
    intro xs.
    unfold sort_chars.
    rewrite Hsort_string_forward.
    reflexivity.
  }
  assert (Hrev_snoc : forall cur x,
    string_of_list (rev (cur ++ cons x nil)) =
    String (ascii_of x) (string_of_list (rev cur))).
  {
    intros cur x.
    rewrite rev_app_distr.
    simpl.
    rewrite Hstring_app.
    simpl.
    reflexivity.
  }
  assert (Hspace_bool_of : forall z,
    0 <= z < 256 ->
    is_space_bool (ascii_of z) = is_space z).
  {
    intros z Hz.
    destruct (Z.eq_dec z 32) as [-> | Hzneq].
    - unfold is_space_bool, is_space, ascii_of.
      rewrite Z.eqb_refl.
      reflexivity.
    - unfold is_space_bool, is_space, ascii_of.
      rewrite Z.eqb_neq by exact Hzneq.
      destruct (ascii_dec (ascii_of_nat (Z.to_nat z)) " "%char) as [Heq | Hneq].
      + exfalso.
        apply Hzneq.
        apply (f_equal Z.of_nat) in (f_equal nat_of_ascii Heq).
        rewrite nat_ascii_embedding in H by (apply Z2Nat.inj_lt; lia).
        simpl in H.
        rewrite Z2Nat.id in H by lia.
        lia.
      + reflexivity.
  }
  assert (Hprefix_state : forall n prefix x,
    n <= length prefix ->
    anti_state_nat n (prefix ++ x :: nil) = anti_state_nat n prefix).
  {
    induction n as [|n IH]; intros prefix x Hle; simpl; [reflexivity |].
    destruct prefix as [|a prefix]; simpl in Hle; [lia |].
    rewrite IH by lia.
    rewrite Znth_app1.
    - reflexivity.
    - rewrite Zlength_correct.
      simpl.
      lia.
  }
  assert (Hstate_fold : forall xs,
    anti_state_nat (length xs) xs = fold_left anti_step_state xs (nil, nil)).
  {
    intro xs.
    induction xs using rev_ind.
    - reflexivity.
    - rewrite app_length.
      simpl.
      rewrite (Hprefix_state (length xs) xs x) by (rewrite app_length; lia).
      rewrite Znth_app2.
      2: { rewrite Zlength_correct. lia. }
      replace (Z.of_nat (length xs) - Zlength xs) with 0 by (rewrite Zlength_correct; lia).
      simpl.
      rewrite IHxs.
      rewrite fold_left_app.
      simpl.
      reflexivity.
  }
  assert (Hfold_string : forall xs out cur,
    ascii_range xs ->
    string_of_list
      (fst (fold_left anti_step_state xs (out, cur)) ++
       sort_chars (snd (fold_left anti_step_state xs (out, cur)))) =
    (string_of_list out ++ anti_shuffle_aux (string_of_list xs) (string_of_list (rev cur)))%string).
  {
    induction xs as [|x xs IH]; intros out cur Hrange.
    - simpl.
      rewrite Hstring_app, Hsort_string.
      reflexivity.
    - assert (Hxrange : 0 <= x < 256).
      {
        specialize (Hrange 0).
        assert (0 <= 0 < Zlength (x :: xs)) by (simpl; lia).
        specialize (Hrange H).
        simpl in Hrange.
        exact Hrange.
      }
      assert (Hrange_tail : ascii_range xs).
      {
        intros k Hk.
        specialize (Hrange (k + 1)).
        assert (0 <= k + 1 < Zlength (x :: xs)) by (simpl; lia).
        specialize (Hrange H).
        simpl in Hrange.
        exact Hrange.
      }
      simpl fold_left.
      rewrite Hspace_bool_of by exact Hxrange.
      unfold is_space.
      destruct (Z.eqb x 32) eqn:Hxspace.
      + rewrite IH by exact Hrange_tail.
        rewrite Hstring_app, Hstring_app, Hsort_string.
        replace (ascii_of 32) with " "%char by reflexivity.
        simpl.
        reflexivity.
      + rewrite IH by exact Hrange_tail.
        rewrite Hrev_snoc.
        reflexivity.
  }
  assert (Hrange0 : ascii_range l).
  { exact H9. }
  pose proof (Hfold_string l nil nil Hrange0) as Hspec.
  unfold anti_shuffle_impl in Hspec.
  simpl in Hspec.
  rewrite Hstate_fold in Hspec.
  split_pure_spatial.
  - unfold anti_shuffle_output.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out
      ((out_len + cur_len) + 1)
      (app (app (anti_out_prefix len l) (sort_chars (anti_cur_prefix len l))) (cons 0 nil))).
    cancel (CharArray.undef_seg out ((out_len + cur_len) + 1) cap).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold anti_shuffle_output.
      rewrite Zlength_app, Hsort_len.
      lia.
    + exact Hspec.
Qed.

Lemma proof_of_p086_anti_shuffle_return_wit_1 : p086_anti_shuffle_return_wit_1.
Proof.
  pre_process.
  Exists (anti_shuffle_output l).
  split_pure_spatial.
  - cancel (CharArray.full out ((Zlength (anti_shuffle_output l)) + 1)
      (app (anti_shuffle_output l) (cons 0 nil))).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_8_pure : p086_anti_shuffle_partial_solve_wit_8_pure.
Proof.
  pre_process.
  assert (Hinsert_len : forall c xs, Zlength (insert_char c xs) = Zlength xs + 1).
  {
    intros c xs.
    induction xs as [|a xs IH]; simpl; lia.
  }
  assert (Hsort_len : forall xs, Zlength (sort_chars xs) = Zlength xs).
  {
    intro xs.
    unfold sort_chars.
    rewrite Zlength_rev.
    induction (rev xs) as [|a ys IH]; simpl; [reflexivity |].
    rewrite Hinsert_len, IH.
    lia.
  }
  split_pures; dump_pre_spatial; try lia; try assumption.
  rewrite Hsort_len.
  assumption.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_10_pure : p086_anti_shuffle_partial_solve_wit_10_pure.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_11_pure : p086_anti_shuffle_partial_solve_wit_11_pure.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hinsert_len : forall c xs, Zlength (insert_char c xs) = Zlength xs + 1).
  {
    intros c xs.
    induction xs as [|a xs IH]; simpl; lia.
  }
  assert (Hsort_len : forall xs, Zlength (sort_chars xs) = Zlength xs).
  {
    intro xs.
    unfold sort_chars.
    rewrite Zlength_rev.
    induction (rev xs) as [|a ys IH]; simpl; [reflexivity |].
    rewrite Hinsert_len, IH.
    lia.
  }
  split_pures; dump_pre_spatial; try lia; try assumption.
  rewrite Hsort_len.
  assumption.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_12_pure : p086_anti_shuffle_partial_solve_wit_12_pure.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hinsert_len : forall c xs, Zlength (insert_char c xs) = Zlength xs + 1).
  {
    intros c xs.
    induction xs as [|a xs IH]; simpl; lia.
  }
  assert (Hsort_len : forall xs, Zlength (sort_chars xs) = Zlength xs).
  {
    intro xs.
    unfold sort_chars.
    rewrite Zlength_rev.
    induction (rev xs) as [|a ys IH]; simpl; [reflexivity |].
    rewrite Hinsert_len, IH.
    lia.
  }
  split_pures; dump_pre_spatial; try lia; try assumption.
  rewrite Hsort_len.
  assumption.
Qed.
