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
From SimpleC.EE.CAV.verify_20260616_1720433170_p044_change_base Require Import p044_change_base_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p044_change_base.
Local Open Scope sac.

Lemma proof_of_p044_change_base_safety_wit_12 : p044_change_base_safety_wit_12.
Proof.
  pre_process.
  repeat match goal with
  | H : problem_44_pre _ _ |- _ => unfold problem_44_pre in H
  | H : base_count_state _ _ _ _ |- _ => unfold base_count_state in H
  end.
  lia.
Qed.

Lemma proof_of_p044_change_base_safety_wit_15 : p044_change_base_safety_wit_15.
Proof.
  pre_process.
  repeat match goal with
  | H : problem_44_pre _ _ |- _ => unfold problem_44_pre in H
  end.
  lia.
Qed.

Lemma proof_of_p044_change_base_safety_wit_19 : p044_change_base_safety_wit_19.
Proof.
  pre_process.
  repeat match goal with
  | H : problem_44_pre _ _ |- _ => unfold problem_44_pre in H
  end.
  lia.
Qed.

Lemma proof_of_p044_change_base_safety_wit_23 : p044_change_base_safety_wit_23.
Proof.
  pre_process.
  repeat match goal with
  | H : problem_44_pre _ _ |- _ => unfold problem_44_pre in H
  | H : base_fill_full_state _ _ _ _ _ |- _ => unfold base_fill_full_state in H
  | H : base_fill_state _ _ _ _ _ |- _ => unfold base_fill_state in H
  end.
  lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_1 : p044_change_base_entail_wit_1.
Proof.
  pre_process.
  Exists.
  unfold base_count_state, base_digits_pos.
  rewrite Z.leb_gt by lia.
  rewrite Z.leb_gt by lia.
  simpl.
  lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_2 : p044_change_base_entail_wit_2.
Proof.
  pre_process.
  repeat match goal with
  | H : problem_44_pre _ _ |- _ => unfold problem_44_pre in H
  | H : base_count_state _ _ _ _ |- _ => unfold base_count_state in H
  end.
  unfold base_count_state.
  assert (Hlen_step :
      Zlength (base_digits_pos t base_pre) =
      1 + Zlength (base_digits_pos (t / base_pre) base_pre)).
  {
    unfold base_digits_pos.
    rewrite Z.leb_gt by lia.
    rewrite (base_digits_equation t base_pre).
    rewrite Z.leb_gt by lia.
    rewrite Z.leb_gt by lia.
    destruct (Z.ltb_spec t base_pre).
    - assert (t / base_pre = 0) by (apply Z.div_small; lia).
      rewrite H4.
      rewrite Z.leb_refl.
      simpl.
      lia.
    - rewrite Z.leb_gt by (apply Z.div_pos; lia).
      rewrite Zlength_app.
      rewrite Zlength_cons, Zlength_nil.
      lia.
  }
  split; [apply Z.div_pos; lia|].
  split; [lia|].
  lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_3 : p044_change_base_entail_wit_3.
Proof.
  pre_process.
  repeat match goal with
  | H : problem_44_pre _ _ |- _ => unfold problem_44_pre in H
  | H : base_count_state _ _ _ _ |- _ => unfold base_count_state in H
  end.
  assert (Ht : t = 0) by lia.
  subst t.
  unfold base_digits_pos.
  rewrite Z.leb_refl.
  rewrite Z.leb_gt by lia.
  simpl.
  lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_4 : p044_change_base_entail_wit_4.
Proof.
  pre_process.
  sep_apply CharArray.undef_full_to_undef_seg.
  unfold repeat_Z.
  simpl.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (digits + 1)).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_5 : p044_change_base_entail_wit_5.
Proof.
  pre_process.
  rewrite repeat_Z_tail.
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (repeat_Z 0 i ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (total + 1)).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_6 : p044_change_base_entail_wit_6.
Proof.
  pre_process.
  assert (Hi : i = total + 1) by lia.
  subst i.
  Exists (repeat_Z 0 total).
  rewrite (CharArray.undef_seg_empty out (total + 1)).
  rewrite repeat_Z_tail.
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (repeat_Z 0 total ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold base_fill_full_state, base_fill_state, base_digits_pos.
      rewrite Z.leb_gt by lia.
      exists (@nil Z).
      split.
      * repeat split; try lia.
        rewrite app_nil_r.
        reflexivity.
      * reflexivity.
Qed.

Lemma proof_of_p044_change_base_entail_wit_7 : p044_change_base_entail_wit_7.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p044_change_base_entail_wit_8 : p044_change_base_entail_wit_8.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p044_change_base_entail_wit_9 : p044_change_base_entail_wit_9.
Proof.
Admitted.

Lemma proof_of_p044_change_base_entail_wit_10 : p044_change_base_entail_wit_10.
Proof.
Admitted.

Lemma proof_of_p044_change_base_return_wit_1 : p044_change_base_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2 len_2.
  split_pure_spatial.
  - cancel (CharArray.full out (len_2 + 1) (app out_l_2 (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_p044_change_base_return_wit_2 : p044_change_base_return_wit_2.
Proof.
Admitted.

Lemma proof_of_p044_change_base_partial_solve_wit_4_pure : p044_change_base_partial_solve_wit_4_pure.
Proof.
  pre_process.
  lia.
Qed.
