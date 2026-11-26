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
From SimpleC.EE.CAV.verify_20260620_14584514343_p086_anti_shuffle Require Import p086_anti_shuffle_goal.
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
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_2 (len + 1)).
  rewrite (CharArray.seg_empty retval_2 0 0).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_3 (len + 1)).
  rewrite (CharArray.seg_empty retval_3 0 0).
  entailer!.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  - unfold anti_out_prefix, anti_cur_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite app_Znth1 in H1 by lia.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold anti_step_state.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hstate.
    simpl.
    unfold is_space.
    replace (Znth i l 0 =? 32)%Z with true by (symmetry; apply Z.eqb_eq; exact H1).
    simpl.
    rewrite app_assoc.
    cancel (CharArray.full out (out_len + cur_len + 1)
              ((out0 ++ sort_chars cur0) ++ 32 :: nil)).
    sep_apply_l_atomic (CharArray.full_to_undef_full cur cur_len (sort_chars cur0)).
    sep_apply_l_atomic (CharArray.undef_full_to_undef_seg cur cur_len).
    sep_apply_l_atomic (CharArray.undef_seg_merge_to_undef_seg cur 0 cur_len cap).
    + entailer!.
    + rewrite (CharArray.full_empty cur 0).
      entailer!.
  - unfold anti_cur_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite app_Znth1 in H1 by lia.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold anti_step_state.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hstate.
    simpl.
    unfold is_space.
    replace (Znth i l 0 =? 32)%Z with true by (symmetry; apply Z.eqb_eq; exact H1).
    reflexivity.
  - unfold anti_out_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite app_Znth1 in H1 by lia.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold anti_step_state.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hstate.
    simpl.
    unfold is_space.
    replace (Znth i l 0 =? 32)%Z with true by (symmetry; apply Z.eqb_eq; exact H1).
    simpl.
    unfold anti_out_prefix in H16.
    unfold anti_cur_prefix in H17.
    rewrite Hstate in H16, H17.
    simpl in H16, H17.
    assert (Hsort_len: forall xs, Zlength (sort_chars xs) = Zlength xs).
    {
      assert (Hinsert_len: forall c xs, Zlength (insert_char c xs) = Zlength xs + 1).
      {
        intros c xs; induction xs as [|a xs IH]; simpl.
        - rewrite Zlength_cons, Zlength_nil. lia.
        - unfold ascii_le; destruct (Nat.leb (nat_of_ascii (ascii_of c)) (nat_of_ascii (ascii_of a))); simpl; rewrite ?Zlength_cons; try rewrite IH; lia.
      }
      assert (Hforward_len: forall xs, Zlength (sort_chars_forward xs) = Zlength xs).
      {
        intros xs; induction xs as [|a xs IH]; simpl.
        - reflexivity.
        - rewrite Hinsert_len, IH, Zlength_cons. lia.
      }
      intro xs. unfold sort_chars.
      rewrite Hforward_len.
      rewrite !Zlength_correct, rev_length.
      reflexivity.
    }
    rewrite Zlength_app, Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Hsort_len.
    lia.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  - unfold anti_out_prefix, anti_cur_prefix.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    rewrite app_Znth1 in H0 by lia.
    rewrite app_Znth1 by lia.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold anti_step_state.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hstate.
    simpl.
    unfold is_space.
    apply Z.eqb_neq in H0.
    rewrite H0.
    simpl.
    cancel (CharArray.full out out_len out0).
    cancel (CharArray.full cur (cur_len + 1) (cur0 ++ Znth i l 0 :: nil)).
  - unfold anti_cur_prefix.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    rewrite app_Znth1 in H0 by lia.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold anti_step_state.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hstate.
    simpl.
    unfold is_space.
    apply Z.eqb_neq in H0.
    rewrite H0.
    simpl.
    unfold anti_cur_prefix in H16.
    rewrite Hstate in H16.
    simpl in H16.
    rewrite H16.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - unfold anti_out_prefix.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    rewrite app_Znth1 in H0 by lia.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold anti_step_state.
    destruct (anti_state_nat (Z.to_nat i) l) as [out0 cur0] eqn:Hstate.
    simpl.
    unfold is_space.
    apply Z.eqb_neq in H0.
    rewrite H0.
    simpl.
    unfold anti_out_prefix in H15.
    rewrite Hstate in H15.
    simpl in H15.
    exact H15.
Qed.
