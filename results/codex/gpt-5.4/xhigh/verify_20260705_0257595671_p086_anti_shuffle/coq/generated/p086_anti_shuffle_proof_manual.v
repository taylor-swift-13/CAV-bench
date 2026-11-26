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
From SimpleC.EE.CAV.verify_20260705_0257595671_p086_anti_shuffle Require Import p086_anti_shuffle_goal.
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
  Exists l_3 l_2.
  unfold anti_out_prefix, anti_cur_prefix, anti_state_nat.
  simpl.
  subst retval.
  entailer!.
Qed. 

Lemma proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Proof.
  pre_process.
  do 2 prop_apply CharArray.full_Zlength; Intros.
  assert (Hl_len : Zlength l = len).
  {
    match goal with
    | Hs_len : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
        rewrite Zlength_app, Zlength_cons, Zlength_nil in Hs_len; lia
    end.
  }
  assert (Hc : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by (rewrite Hl_len; lia). reflexivity. }
  assert (Hc_neq : Znth i l 0 <> 32).
  { rewrite <- Hc. exact H0. }
  assert (Hout_step : anti_out_prefix (i + 1) l = anti_out_prefix i l).
  {
    unfold anti_out_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold anti_step_state.
    destruct (anti_state_nat (Z.to_nat i) l) as [outp curp] eqn:Hst.
    simpl.
    unfold is_space.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Hspace.
    - apply Z.eqb_eq in Hspace. contradiction.
    - reflexivity.
  }
  assert (Hcur_step : anti_cur_prefix (i + 1) l = (anti_cur_prefix i l ++ Znth i l 0 :: nil)%list).
  {
    unfold anti_cur_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold anti_step_state.
    destruct (anti_state_nat (Z.to_nat i) l) as [outp curp] eqn:Hst.
    simpl.
    unfold is_space.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Hspace.
    - apply Z.eqb_eq in Hspace. contradiction.
    - reflexivity.
  }
  assert (0 < Zlength cur_tail_2) as Hcur_tail_pos by lia.
  destruct cur_tail_2 as [| a cur_tail].
  { rewrite Zlength_nil in Hcur_tail_pos. lia. }
  Exists cur_tail out_tail_2.
  entailer!.
  - rewrite Hout_step.
    rewrite Hcur_step.
    rewrite replace_Znth_app_r by lia.
    rewrite H15.
    rewrite replace_Znth_nothing by lia.
    simpl.
    rewrite Hc.
    rewrite <- app_assoc.
    replace (Zlength (anti_cur_prefix i l) - Zlength (anti_cur_prefix i l)) with 0 by lia.
    simpl.
    replace (replace_Znth 0 (Znth i l 0) (a :: cur_tail)) with (Znth i l 0 :: cur_tail) by reflexivity.
    cancel.
  - rewrite Zlength_cons in H20. lia.
  - rewrite Zlength_cons in H18. lia.
  - rewrite Hcur_step.
    rewrite Zlength_app, Zlength_cons, Zlength_nil, H15; lia.
  - rewrite Hout_step.
    exact H14.
Qed. 

Lemma proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Proof.
  pre_process.
  do 2 prop_apply CharArray.full_Zlength; Intros.
  assert (Hsort_len : forall xs, Zlength (sort_chars xs) = Zlength xs).
  {
    intros xs.
    unfold sort_chars.
    assert (Hforward_len : forall ys, Zlength (sort_chars_forward ys) = Zlength ys).
    {
      intros ys.
      induction ys as [| a ys IH]; simpl.
      - reflexivity.
      - assert (Hinsert_len : forall c zs, Zlength (insert_char c zs) = Zlength zs + 1).
        {
          intros c zs.
          induction zs as [| b zs IHzs]; simpl.
          - reflexivity.
          - destruct (ascii_le c b).
            + repeat rewrite Zlength_cons; lia.
            + repeat rewrite Zlength_cons.
              rewrite IHzs.
              lia.
        }
        rewrite (Hinsert_len a (sort_chars_forward ys)).
        rewrite IH.
        rewrite Zlength_cons.
        lia.
    }
    rewrite Hforward_len.
    repeat rewrite Zlength_correct.
    rewrite length_rev.
    reflexivity.
  }
  assert (Hlen_le : len <= Zlength l).
  {
    destruct (Z_le_gt_dec len (Zlength l)) as [Hlen_le | Hlen_gt]; [assumption |].
    pose proof (Zlength_nonneg l) as Hl_nonneg.
    assert (0 <= Zlength l < len) as Hl_contra by lia.
    specialize (H13 (Zlength l) Hl_contra).
    unfold Znth in H13.
    rewrite Zlength_correct in H13.
    rewrite nth_overflow in H13 by lia.
    contradiction.
  }
  assert (Hc : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  assert (Hspace : Znth i l 0 = 32).
  { rewrite <- Hc. exact H0. }
  assert (Hout_step : anti_out_prefix (i + 1) l = (anti_out_prefix i l ++ sort_chars (anti_cur_prefix i l) ++ 32 :: nil)%list).
  {
    unfold anti_out_prefix, anti_cur_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (anti_state_nat (Z.to_nat i) l) as [outp curp] eqn:Hst.
    simpl.
    unfold anti_step_state.
    unfold is_space.
    rewrite Hspace.
    reflexivity.
  }
  assert (Hcur_step : anti_cur_prefix (i + 1) l = nil).
  {
    unfold anti_out_prefix, anti_cur_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (anti_state_nat (Z.to_nat i) l) as [outp curp] eqn:Hst.
    simpl.
    unfold anti_step_state.
    unfold is_space.
    rewrite Hspace.
    reflexivity.
  }
  assert (Hsub_len : Zlength (sublist cur_len (cap - out_len) out_tail_2) = cap - out_len - cur_len).
  {
    rewrite Zlength_sublist.
    - lia.
    - split; [lia |].
      rewrite H19.
      lia.
  }
  assert (0 < Zlength (sublist cur_len (cap - out_len) out_tail_2)) as Htail_pos.
  {
    rewrite Hsub_len.
    lia.
  }
  destruct (sublist cur_len (cap - out_len) out_tail_2) as [| a out_tail] eqn:Hsub.
  { rewrite Zlength_nil in Htail_pos. lia. }
  assert (Hout_tail_len : Zlength out_tail = cap - (out_len + cur_len + 1)).
  {
    rewrite Zlength_cons in Hsub_len.
    lia.
  }
  Exists ((sort_chars (anti_cur_prefix i l) ++ cur_tail_2)%list) out_tail.
  entailer!.
  - rewrite Hout_step.
    rewrite Hcur_step.
    rewrite replace_Znth_app_r by (rewrite Zlength_app, Hsort_len, H15; lia).
    rewrite replace_Znth_nothing by (rewrite Zlength_app, Hsort_len, H14, H15; lia).
    simpl.
    rewrite <- app_assoc.
    replace (out_len + cur_len - Zlength (anti_out_prefix i l ++ sort_chars (anti_cur_prefix i l))) with 0 by (rewrite Zlength_app, Hsort_len, H14, H15; lia).
    simpl.
    replace (replace_Znth 0 32 (a :: out_tail)) with (32 :: out_tail) by reflexivity.
    change ((32 :: out_tail)%list) with (((32 :: nil)%list ++ out_tail)%list).
    replace ((anti_out_prefix i l ++ sort_chars (anti_cur_prefix i l) ++ (32 :: nil) ++ out_tail)%list)
      with (((anti_out_prefix i l ++ sort_chars (anti_cur_prefix i l) ++ 32 :: nil)%list ++ out_tail)%list).
    2:{
      repeat rewrite <- app_assoc.
      reflexivity.
    }
    cancel.
  - rewrite Hcur_step.
    reflexivity.
  - rewrite Hout_step.
    rewrite Zlength_app, Zlength_app, Zlength_cons, Zlength_nil, Hsort_len, H14, H15.
    lia.
Qed. 

Lemma proof_of_p086_anti_shuffle_entail_wit_3 : p086_anti_shuffle_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_8_pure : p086_anti_shuffle_partial_solve_wit_8_pure.
Proof.
  pre_process.
  assert (Hsort_len : forall xs, Zlength (sort_chars xs) = Zlength xs).
  {
    intros xs.
    unfold sort_chars.
    assert (Hforward_len : forall ys, Zlength (sort_chars_forward ys) = Zlength ys).
    {
      intros ys.
      induction ys as [| a ys IH]; simpl.
      - reflexivity.
      - assert (Hinsert_len : forall c zs, Zlength (insert_char c zs) = Zlength zs + 1).
        {
          intros c zs.
          induction zs as [| b zs IHzs]; simpl.
          - reflexivity.
          - destruct (ascii_le c b).
            + repeat rewrite Zlength_cons; lia.
            + repeat rewrite Zlength_cons.
              rewrite IHzs.
              lia.
        }
        rewrite (Hinsert_len a (sort_chars_forward ys)).
        rewrite IH.
        rewrite Zlength_cons.
        lia.
    }
    rewrite Hforward_len.
    repeat rewrite Zlength_correct.
    rewrite length_rev.
    reflexivity.
  }
  assert (Zlength (sort_chars (anti_cur_prefix i l)) = cur_len) as Hcur_sort.
  {
    rewrite Hsort_len.
    match goal with
    | Hcur : cur_len = Zlength (anti_cur_prefix i l) |- _ =>
        symmetry; exact Hcur
    end.
  }
  entailer!.
Qed. 

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_10_pure : p086_anti_shuffle_partial_solve_wit_10_pure.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  entailer!.
  - rewrite Hi.
    reflexivity.
  - rewrite <- Hi.
    match goal with
    | Hcur : cur_len = Zlength (anti_cur_prefix i l) |- _ =>
        symmetry; exact Hcur
    end.
Qed. 

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_11_pure : p086_anti_shuffle_partial_solve_wit_11_pure.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  assert (Hsort_len : forall xs, Zlength (sort_chars xs) = Zlength xs).
  {
    intros xs.
    unfold sort_chars.
    assert (Hforward_len : forall ys, Zlength (sort_chars_forward ys) = Zlength ys).
    {
      intros ys.
      induction ys as [| a ys IH]; simpl.
      - reflexivity.
      - assert (Hinsert_len : forall c zs, Zlength (insert_char c zs) = Zlength zs + 1).
        {
          intros c zs.
          induction zs as [| b zs IHzs]; simpl.
          - reflexivity.
          - destruct (ascii_le c b).
            + repeat rewrite Zlength_cons; lia.
            + repeat rewrite Zlength_cons.
              rewrite IHzs.
              lia.
        }
        rewrite (Hinsert_len a (sort_chars_forward ys)).
        rewrite IH.
        rewrite Zlength_cons.
        lia.
    }
    rewrite Hforward_len.
    repeat rewrite Zlength_correct.
    rewrite length_rev.
    reflexivity.
  }
  assert (Zlength (sort_chars (anti_cur_prefix len l)) = cur_len) as Hcur_sort.
  {
    rewrite Hsort_len.
    rewrite <- Hi.
    match goal with
    | Hcur : cur_len = Zlength (anti_cur_prefix i l) |- _ =>
        symmetry; exact Hcur
    end.
  }
  entailer!.
  - rewrite Hi.
    reflexivity.
  - rewrite <- Hi.
    match goal with
    | Hout : out_len = Zlength (anti_out_prefix i l) |- _ =>
        symmetry; exact Hout
    end.
Qed. 

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_12_pure : p086_anti_shuffle_partial_solve_wit_12_pure.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  assert (Hsort_len : forall xs, Zlength (sort_chars xs) = Zlength xs).
  {
    intros xs.
    unfold sort_chars.
    assert (Hforward_len : forall ys, Zlength (sort_chars_forward ys) = Zlength ys).
    {
      intros ys.
      induction ys as [| a ys IH]; simpl.
      - reflexivity.
      - assert (Hinsert_len : forall c zs, Zlength (insert_char c zs) = Zlength zs + 1).
        {
          intros c zs.
          induction zs as [| b zs IHzs]; simpl.
          - reflexivity.
          - destruct (ascii_le c b).
            + repeat rewrite Zlength_cons; lia.
            + repeat rewrite Zlength_cons.
              rewrite IHzs.
              lia.
        }
        rewrite (Hinsert_len a (sort_chars_forward ys)).
        rewrite IH.
        rewrite Zlength_cons.
        lia.
    }
    rewrite Hforward_len.
    repeat rewrite Zlength_correct.
    rewrite length_rev.
    reflexivity.
  }
  assert (Zlength (sort_chars (anti_cur_prefix len l)) = cur_len) as Hcur_sort.
  {
    rewrite Hsort_len.
    rewrite <- Hi.
    match goal with
    | Hcur : cur_len = Zlength (anti_cur_prefix i l) |- _ =>
        symmetry; exact Hcur
    end.
  }
  entailer!.
Qed. 
