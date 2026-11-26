Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_14505731619_p144_simplify Require Import p144_simplify_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma proof_of_p144_simplify_safety_wit_7 : p144_simplify_safety_wit_7.
Proof.
  pre_process.
  assert (Hi_lt : i < sx).
  { eapply fraction_parts_only_slash_prefix in H15; eauto; lia. }
  pose proof (fraction_parts_prefix_digit _ _ _ _ _ H15 ltac:(lia)) as Hd.
  pose proof (digit_char_value_range _ Hd) as Hv.
  unfold fraction_values_safe in H17.
  unfold fraction_parts in H15.
  destruct H15 as [_ & _ & _ & _ & _ & _ & Hprefix & _ & _].
  specialize (Hprefix i). assert (0 <= i <= sx) by lia. specialize (Hprefix H).
  destruct H17 as (Hax & _ & _ & _).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Proof.
  pre_process.
  assert (Hi_lt : i < sx).
  { eapply fraction_parts_only_slash_prefix in H15; eauto; lia. }
  pose proof (fraction_parts_prefix_digit _ _ _ _ _ H15 ltac:(lia)) as Hd.
  pose proof (digit_char_value_range _ Hd) as Hv.
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_9 : p144_simplify_safety_wit_9.
Proof.
  pre_process.
  unfold fraction_parts in H15.
  destruct H15 as [_ & _ & _ & _ & _ & _ & Hprefix & _ & _].
  specialize (Hprefix i). assert (0 <= i <= sx) by lia. specialize (Hprefix H).
  unfold fraction_values_safe in H17.
  destruct H17 as (Hax & _ & _ & _).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_15 : p144_simplify_safety_wit_15.
Proof.
  pre_process.
  pose proof (fraction_parts_suffix_digit _ _ _ _ _ H15 ltac:(lia)) as Hd.
  pose proof (digit_char_value_range _ Hd) as Hv.
  unfold fraction_values_safe in H17.
  destruct H17 as (_ & Hbx & _ & _).
  unfold fraction_parts in H15.
  destruct H15 as [_ & _ & _ & _ & _ & _ & _ & Hsuffix & _].
  specialize (Hsuffix i). assert (sx + 1 <= i <= lenx) by lia. specialize (Hsuffix H).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_16 : p144_simplify_safety_wit_16.
Proof.
  pre_process.
  pose proof (fraction_parts_suffix_digit _ _ _ _ _ H15 ltac:(lia)) as Hd.
  pose proof (digit_char_value_range _ Hd) as Hv.
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_17 : p144_simplify_safety_wit_17.
Proof.
  pre_process.
  unfold fraction_values_safe in H16.
  destruct H16 as (_ & Hbx & _ & _).
  unfold fraction_parts in H14.
  destruct H14 as [_ & _ & _ & _ & _ & _ & _ & Hsuffix & _].
  specialize (Hsuffix i). assert (sx + 1 <= i <= lenx) by lia. specialize (Hsuffix H).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_23 : p144_simplify_safety_wit_23.
Proof.
  pre_process.
  assert (Hi_lt : i < sn).
  { eapply fraction_parts_only_slash_prefix in H18; eauto; lia. }
  pose proof (fraction_parts_prefix_digit _ _ _ _ _ H18 ltac:(lia)) as Hd.
  pose proof (digit_char_value_range _ Hd) as Hv.
  unfold fraction_values_safe in H20.
  destruct H20 as (_ & _ & Hcn & _).
  unfold fraction_parts in H18.
  destruct H18 as [_ & _ & _ & _ & _ & _ & Hprefix & _ & _].
  specialize (Hprefix i). assert (0 <= i <= sn) by lia. specialize (Hprefix H).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_24 : p144_simplify_safety_wit_24.
Proof.
  pre_process.
  assert (Hi_lt : i < sn).
  { eapply fraction_parts_only_slash_prefix in H18; eauto; lia. }
  pose proof (fraction_parts_prefix_digit _ _ _ _ _ H18 ltac:(lia)) as Hd.
  pose proof (digit_char_value_range _ Hd) as Hv.
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_25 : p144_simplify_safety_wit_25.
Proof.
  pre_process.
  unfold fraction_values_safe in H20.
  destruct H20 as (_ & _ & Hcn & _).
  unfold fraction_parts in H18.
  destruct H18 as [_ & _ & _ & _ & _ & _ & Hprefix & _ & _].
  specialize (Hprefix i). assert (0 <= i <= sn) by lia. specialize (Hprefix H).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_31 : p144_simplify_safety_wit_31.
Proof.
  pre_process.
  pose proof (fraction_parts_suffix_digit _ _ _ _ _ H18 ltac:(lia)) as Hd.
  pose proof (digit_char_value_range _ Hd) as Hv.
  unfold fraction_values_safe in H20.
  destruct H20 as (_ & _ & _ & Hdn).
  unfold fraction_parts in H18.
  destruct H18 as [_ & _ & _ & _ & _ & _ & _ & Hsuffix & _].
  specialize (Hsuffix i). assert (sn + 1 <= i <= lenn) by lia. specialize (Hsuffix H).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_32 : p144_simplify_safety_wit_32.
Proof.
  pre_process.
  pose proof (fraction_parts_suffix_digit _ _ _ _ _ H18 ltac:(lia)) as Hd.
  pose proof (digit_char_value_range _ Hd) as Hv.
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_33 : p144_simplify_safety_wit_33.
Proof.
  pre_process.
  unfold fraction_values_safe in H19.
  destruct H19 as (_ & _ & _ & Hdn).
  unfold fraction_parts in H17.
  destruct H17 as [_ & _ & _ & _ & _ & _ & _ & Hsuffix & _].
  specialize (Hsuffix i). assert (sn + 1 <= i <= lenn) by lia. specialize (Hsuffix H).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_37 : p144_simplify_safety_wit_37.
Proof.
  pre_process.
  unfold fraction_values_safe in H18.
  destruct H18 as (Ha & _ & Hc & _).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_38 : p144_simplify_safety_wit_38.
Proof.
  pre_process.
  unfold fraction_values_safe in H19.
  destruct H19 as (_ & Hb & _ & Hd).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_39 : p144_simplify_safety_wit_39.
Proof.
  pre_process.
  unfold fraction_values_safe in H19.
  destruct H19 as (_ & Hb & _ & Hd).
  split_pures; lia.
Qed.

Lemma proof_of_p144_simplify_entail_wit_1 : p144_simplify_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + unfold parse_digits. simpl. reflexivity.
    + lia.
    + lia.
    + exact H12.
    + exact H13.
    + exact H14.
    + exact H15.
Qed.

Lemma proof_of_p144_simplify_entail_wit_2 : p144_simplify_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - assert (Hi_lt : i < sx).
    { eapply fraction_parts_only_slash_prefix in H15; eauto; lia. }
    pose proof (fraction_parts_prefix_digit _ _ _ _ _ H15 ltac:(lia)) as Hd.
    split_pures.
    + lia.
    + lia.
    + rewrite parse_digits_sublist_step by (try lia; exact Hd).
      unfold digit_value. lia.
    + lia.
    + lia.
    + lia.
    + exact H16.
    + exact H17.
    + exact H18.
    + exact H19.
Qed.

Lemma proof_of_p144_simplify_entail_wit_3 : p144_simplify_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - assert (Hi_eq : i = sx).
    { eapply fraction_parts_only_slash_prefix; eauto; lia. }
    subst i.
    split_pures.
    + lia.
    + lia.
    + unfold fraction_parts in H15. tauto.
    + rewrite <- H8. unfold parse_digits. simpl. reflexivity.
    + lia.
    + lia.
    + exact H16.
    + exact H17.
    + exact H18.
    + exact H19.
Qed.

Lemma proof_of_p144_simplify_entail_wit_4 : p144_simplify_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - pose proof (fraction_parts_suffix_digit _ _ _ _ _ H15 ltac:(lia)) as Hd.
    split_pures.
    + lia.
    + lia.
    + lia.
    + rewrite parse_digits_sublist_step by (try lia; exact Hd).
      unfold digit_value. lia.
    + lia.
    + lia.
    + exact H16.
    + exact H17.
    + exact H18.
    + exact H19.
Qed.

Lemma proof_of_p144_simplify_entail_wit_5 : p144_simplify_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + unfold parse_digits. simpl. reflexivity.
    + lia.
    + exact H15.
    + exact H16.
    + exact H17.
    + exact H18.
Qed.

Lemma proof_of_p144_simplify_entail_wit_6 : p144_simplify_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - assert (Hi_lt : i < sn).
    { eapply fraction_parts_only_slash_prefix in H18; eauto; lia. }
    pose proof (fraction_parts_prefix_digit _ _ _ _ _ H18 ltac:(lia)) as Hd.
    split_pures.
    + lia.
    + lia.
    + lia.
    + rewrite parse_digits_sublist_step by (try lia; exact Hd).
      unfold digit_value. lia.
    + lia.
    + exact H19.
    + exact H20.
    + exact H21.
    + exact H22.
Qed.

Lemma proof_of_p144_simplify_entail_wit_7 : p144_simplify_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - assert (Hi_eq : i = sn).
    { eapply fraction_parts_only_slash_prefix; eauto; lia. }
    subst i.
    split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + unfold fraction_parts in H18. tauto.
    + rewrite <- H9. unfold parse_digits. simpl. reflexivity.
    + exact H19.
    + exact H20.
    + exact H21.
    + exact H22.
Qed.

Lemma proof_of_p144_simplify_entail_wit_8 : p144_simplify_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - pose proof (fraction_parts_suffix_digit _ _ _ _ _ H18 ltac:(lia)) as Hd.
    split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + rewrite parse_digits_sublist_step by (try lia; exact Hd).
      unfold digit_value. lia.
    + exact H19.
    + exact H20.
    + exact H21.
    + exact H22.
Qed.

Lemma proof_of_p144_simplify_return_wit_1 : p144_simplify_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - split_pures.
    + unfold fraction_parts in H18. tauto.
    + unfold fraction_parts in H18. tauto.
    + unfold problem_144_spec.
      exists sx, sn, ax, bx, cn, dn.
      repeat split; try assumption.
      unfold bool_of. rewrite Z.eqb_neq by lia. reflexivity.
Qed.

Lemma proof_of_p144_simplify_return_wit_2 : p144_simplify_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - split_pures.
    + unfold fraction_parts in H18. tauto.
    + unfold fraction_parts in H18. tauto.
    + unfold problem_144_spec.
      exists sx, sn, ax, bx, cn, dn.
      repeat split; try assumption.
      unfold bool_of. rewrite Z.eqb_eq by lia. reflexivity.
Qed.

Lemma proof_of_p144_simplify_partial_solve_wit_5_pure : p144_simplify_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures.
  - exact H0.
  - split.
    + specialize (H0 0). lia.
    + specialize (H0 (lenn - 1)). lia.
  - exact H1.
  - exact H2.
  - exact H3.
Qed.
