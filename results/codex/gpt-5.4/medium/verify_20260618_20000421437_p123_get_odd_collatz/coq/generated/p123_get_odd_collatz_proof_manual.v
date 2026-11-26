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
From SimpleC.EE.CAV.verify_20260618_20000421437_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Local Open Scope sac.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof.
  pre_process.
  match goal with
  | Hpre : problem_123_pre ?n_pre |- _ =>
      unfold problem_123_pre in Hpre;
      destruct Hpre as [Hnpre_pos Hsafe]
  end.
  assert (Hprefix : odd_collatz_prefix n_pre n_pre (1 :: nil)).
  { constructor; lia. }
  pose proof (Hsafe n_pre (1 :: nil) Hprefix) as Hstep.
  unfold collatz_step_safe in Hstep.
  destruct Hstep as [Hcur [Hnext [Hlen Hhalf]]].
  Exists (1 :: nil)%list.
  sep_apply (IntArray.seg_single retval_2 0 1).
  replace (0 + 1) with 1 by lia.
  split_pure_spatial.
  - cancel (IntArray.seg retval_2 0 1 (1 :: nil)).
    cancel (IntArray.undef_seg retval_2 1 1024).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - repeat split_pures.
    + dump_pre_spatial. unfold problem_123_pre; split; [lia | exact Hsafe].
    + dump_pre_spatial. exact Hprefix.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros _. lia.
    + dump_pre_spatial.
      intros Hmod.
      pose proof (Z.rem_mod_eq_0 n_pre 2 ltac:(lia)) as Hrem_mod.
      apply (proj1 Hrem_mod) in Hmod.
      specialize (Hhalf Hmod).
      rewrite Z.quot_div_nonneg by lia.
      lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. simpl. reflexivity.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_1 : p123_get_odd_collatz_entail_wit_2_1.
Proof.
  pre_process.
  match goal with
  | Hpre : problem_123_pre ?n_pre |- _ =>
      unfold problem_123_pre in Hpre;
      destruct Hpre as [Hnpre_pos Hsafe]
  end.
  assert (Hmod_range : 0 <= n mod 2 < 2) by (apply Z_mod_lt; lia).
  assert (Hmod0 : n mod 2 = 0) by lia.
  assert (Hprefix_next : odd_collatz_prefix n_pre (n ÷ 2) output_l_2).
  { apply odd_collatz_even; auto. }
  pose proof (Hsafe (n ÷ 2) output_l_2 Hprefix_next) as Hstep.
  unfold collatz_step_safe in Hstep.
  destruct Hstep as [Hcur [Hnext [Hlen Hhalf]]].
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 1024).
  - repeat split_pures.
    + dump_pre_spatial. unfold problem_123_pre; split; [lia | exact Hsafe].
    + dump_pre_spatial. exact Hprefix_next.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros Hneq. specialize (Hlen Hneq). lia.
    + dump_pre_spatial.
      intros Hmod.
      pose proof (Z.rem_mod_eq_0 (n ÷ 2) 2 ltac:(lia)) as Hrem_mod.
      apply (proj1 Hrem_mod) in Hmod.
      specialize (Hhalf Hmod).
      rewrite Z.quot_div_nonneg by lia.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_2 : p123_get_odd_collatz_entail_wit_2_2.
Proof.
  pre_process.
  match goal with
  | Hpre : problem_123_pre ?n_pre |- _ =>
      unfold problem_123_pre in Hpre;
      destruct Hpre as [Hnpre_pos Hsafe]
  end.
  assert (Hprefix_next : odd_collatz_prefix n_pre ((n * 3) + 1) (output_l_2 ++ n :: nil)).
  { apply odd_collatz_odd; auto. }
  pose proof (Hsafe ((n * 3) + 1) (output_l_2 ++ n :: nil) Hprefix_next) as Hstep.
  unfold collatz_step_safe in Hstep.
  destruct Hstep as [Hcur [Hnext [Hlen Hhalf]]].
  Exists (output_l_2 ++ n :: nil)%list.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ n :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) 1024).
  - repeat split_pures.
    + dump_pre_spatial. unfold problem_123_pre; split; [lia | exact Hsafe].
    + dump_pre_spatial. exact Hprefix_next.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros Hneq. specialize (Hlen Hneq). lia.
    + dump_pre_spatial.
      intros Hmod.
      pose proof (Z.rem_mod_eq_0 ((n * 3) + 1) 2 ltac:(lia)) as Hrem_mod.
      apply (proj1 Hrem_mod) in Hmod.
      specialize (Hhalf Hmod).
      rewrite Z.quot_div_nonneg by lia.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, H11. lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_partial_solve_wit_5_pure : p123_get_odd_collatz_partial_solve_wit_5_pure.
Proof.
  pre_process.
Qed.
