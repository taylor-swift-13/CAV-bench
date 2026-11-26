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
From SimpleC.EE.CAV.verify_20260710_16465521103_p163_generate_integers Require Import p163_generate_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p163_generate_integers.
Local Open Scope sac.

Lemma proof_of_p163_generate_integers_entail_wit_1_1 : p163_generate_integers_entail_wit_1_1.
Proof.
  pre_process.
  Exists (@nil Z).
  assert (Hempty : generate_prefix_list a_pre a_pre = (@nil Z)).
  {
    unfold generate_prefix_list, digit_candidates.
    simpl.
    repeat match goal with
    | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
    | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
    end; try lia; reflexivity.
  }
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 10).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 10).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try reflexivity;
      try (unfold problem_163_pre, z_min, z_max, generate_bounds in *; lia);
      try (unfold generate_prefix; split; [split; lia | symmetry; exact Hempty]).
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_1_2 : p163_generate_integers_entail_wit_1_2.
Proof.
  pre_process.
  Exists (@nil Z).
  assert (Hempty : generate_prefix_list b_pre b_pre = (@nil Z)).
  {
    unfold generate_prefix_list, digit_candidates.
    simpl.
    repeat match goal with
    | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
    | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
    end; try lia; reflexivity.
  }
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 10).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 10).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try reflexivity;
      try (unfold problem_163_pre, z_min, z_max, generate_bounds in *; lia);
      try (unfold generate_prefix; split; [split; lia | symmetry; exact Hempty]).
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2 : p163_generate_integers_entail_wit_2.
Proof.
  pre_process.
  Exists output_l_2.
  assert (Hlen : Zlength output_l_2 <= 4).
  {
    match goal with
    | Hgp : generate_prefix _ _ _ output_l_2 |- _ =>
        unfold generate_prefix in Hgp;
        destruct Hgp as [_ Hgp];
        rewrite Hgp
    end.
    unfold generate_prefix_list, digit_candidates.
    simpl.
    repeat match goal with
    | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
    | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
    end;
    repeat rewrite Zlength_cons;
    rewrite Zlength_nil;
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 10).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try reflexivity;
      try (unfold problem_163_pre, z_min, z_max, generate_bounds in *; lia);
      try lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3 : p163_generate_integers_entail_wit_3.
Proof.
  pre_process.
  Exists (app output_l_2 (cons i nil)).
  pose proof H15 as Hprefix.
  unfold generate_prefix in Hprefix.
  destruct Hprefix as [Hrange Hprefix_eq].
  assert (Hi_even : i = 2 \/ i = 4 \/ i = 6 \/ i = 8).
  {
    assert (0 < i) by lia.
    assert (Hi_cases :
      i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9)
      by lia.
    destruct Hi_cases as [Hi1 | Hi_cases].
    { subst i. exfalso. vm_compute in H0. discriminate. }
    destruct Hi_cases as [Hi2 | Hi_cases].
    { subst i. auto. }
    destruct Hi_cases as [Hi3 | Hi_cases].
    { subst i. exfalso. vm_compute in H0. discriminate. }
    destruct Hi_cases as [Hi4 | Hi_cases].
    { subst i. auto. }
    destruct Hi_cases as [Hi5 | Hi_cases].
    { subst i. exfalso. vm_compute in H0. discriminate. }
    destruct Hi_cases as [Hi6 | Hi_cases].
    { subst i. auto. }
    destruct Hi_cases as [Hi7 | Hi_cases].
    { subst i. exfalso. vm_compute in H0. discriminate. }
    destruct Hi_cases as [Hi8 | Hi_cases].
    { subst i. auto. }
    assert (Hi9 : i = 9) by tauto.
    subst i. exfalso. vm_compute in H0. discriminate.
  }
  assert (Hstep : generate_prefix_list a (i + 1) = app output_l_2 (cons i nil)).
  {
    destruct Hi_even as [Hi2 | Hi_even].
    - subst i.
      rewrite Hprefix_eq.
      unfold generate_prefix_list, digit_candidates.
      simpl.
      repeat match goal with
      | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
      | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
      end;
      try lia;
      reflexivity.
    - destruct Hi_even as [Hi4 | Hi_even].
      + subst i.
        rewrite Hprefix_eq.
        unfold generate_prefix_list, digit_candidates.
        simpl.
        repeat match goal with
        | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
        | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
        end;
        try lia;
        reflexivity.
      + destruct Hi_even as [Hi6 | Hi8].
        * subst i.
          rewrite Hprefix_eq.
          unfold generate_prefix_list, digit_candidates.
          simpl.
          repeat match goal with
          | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
          | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
          end;
          try lia;
          reflexivity.
        * subst i.
          rewrite Hprefix_eq.
          unfold generate_prefix_list, digit_candidates.
          simpl.
          repeat match goal with
          | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
          | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
          end;
          try lia;
          reflexivity.
  }
  assert (Hgstep : generate_prefix a (i + 1) b (app output_l_2 (cons i nil))).
  {
    unfold generate_prefix.
    split.
    - split; lia.
    - symmetry.
      exact Hstep.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (app output_l_2 (cons i nil))).
    cancel (IntArray.undef_seg data (output_size + 1) 10).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try exact Hgstep;
      try reflexivity;
      try lia;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia);
      try (unfold problem_163_pre, z_min, z_max, generate_bounds in *; lia).
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_4_2 : p163_generate_integers_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  pose proof H14 as Hprefix.
  unfold generate_prefix in Hprefix.
  destruct Hprefix as [Hrange Hprefix_eq].
  assert (Hsame : generate_prefix_list a (i + 1) = output_l_2).
  {
    rewrite Hprefix_eq.
    unfold generate_prefix_list, digit_candidates.
    simpl.
    repeat match goal with
    | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
    | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
    end;
    try lia;
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 10).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try reflexivity;
      try lia;
      try (unfold problem_163_pre, z_min, z_max, generate_bounds in *; lia);
      try (unfold generate_prefix; split; [split; lia | symmetry; exact Hsame]).
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_4_3 : p163_generate_integers_entail_wit_4_3.
Proof.
  pre_process.
  Exists output_l_2.
  pose proof H15 as Hprefix.
  unfold generate_prefix in Hprefix.
  destruct Hprefix as [Hrange Hprefix_eq].
  assert (Hi_odd : i = 1 \/ i = 3 \/ i = 5 \/ i = 7 \/ i = 9).
  {
    assert (0 < i) by lia.
    assert (Hi_cases :
      i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9)
      by lia.
    destruct Hi_cases as [Hi1 | Hi_cases].
    { subst i. auto. }
    destruct Hi_cases as [Hi2 | Hi_cases].
    { subst i. exfalso. apply H. vm_compute. reflexivity. }
    destruct Hi_cases as [Hi3 | Hi_cases].
    { subst i. auto. }
    destruct Hi_cases as [Hi4 | Hi_cases].
    { subst i. exfalso. apply H. vm_compute. reflexivity. }
    destruct Hi_cases as [Hi5 | Hi_cases].
    { subst i. auto. }
    destruct Hi_cases as [Hi6 | Hi_cases].
    { subst i. exfalso. apply H. vm_compute. reflexivity. }
    destruct Hi_cases as [Hi7 | Hi_cases].
    { subst i. auto. }
    destruct Hi_cases as [Hi8 | Hi_cases].
    { subst i. exfalso. apply H. vm_compute. reflexivity. }
    assert (Hi9 : i = 9) by tauto.
    subst i. auto.
  }
  assert (Hsame : generate_prefix_list a (i + 1) = output_l_2).
  {
    destruct Hi_odd as [Hi1 | Hi_odd].
    - subst i.
      rewrite Hprefix_eq.
      unfold generate_prefix_list, digit_candidates.
      simpl.
      repeat match goal with
      | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
      | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
      end;
      try lia;
      reflexivity.
    - destruct Hi_odd as [Hi3 | Hi_odd].
      + subst i.
        rewrite Hprefix_eq.
        unfold generate_prefix_list, digit_candidates.
        simpl.
        repeat match goal with
        | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
        | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
        end;
        try lia;
        reflexivity.
      + destruct Hi_odd as [Hi5 | Hi_odd].
        * subst i.
          rewrite Hprefix_eq.
          unfold generate_prefix_list, digit_candidates.
          simpl.
          repeat match goal with
          | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
          | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
          end;
          try lia;
          reflexivity.
        * destruct Hi_odd as [Hi7 | Hi9].
          -- subst i.
             rewrite Hprefix_eq.
             unfold generate_prefix_list, digit_candidates.
             simpl.
             repeat match goal with
             | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
             | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
             end;
             try lia;
             reflexivity.
          -- subst i.
             rewrite Hprefix_eq.
             unfold generate_prefix_list, digit_candidates.
             simpl.
             repeat match goal with
             | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
             | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
             end;
             try lia;
             reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 10).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try reflexivity;
      try lia;
      try (unfold problem_163_pre, z_min, z_max, generate_bounds in *; lia);
      try (unfold generate_prefix; split; [split; lia | symmetry; exact Hsame]).
Qed.

Lemma proof_of_p163_generate_integers_return_wit_1 : p163_generate_integers_return_wit_1.
Proof.
  pre_process.
  assert (Hcand : forall d : Z, In d digit_candidates <-> 0 < d /\ d < 10 /\ d mod 2 = 0).
  {
    intro d.
    unfold digit_candidates.
    simpl.
    split.
    - intros Hin.
      simpl in Hin.
      destruct Hin as [Hd2 | [Hd4 | [Hd6 | [Hd8 | []]]]];
      subst;
      repeat split;
      vm_compute;
      lia.
    - intros (Hdpos & Hdlt & Hdeven).
      assert (Hd_cases :
        d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9)
        by lia.
      destruct Hd_cases as [Hd1 | Hd_cases].
      { subst d. exfalso. vm_compute in Hdeven. discriminate. }
      destruct Hd_cases as [Hd2 | Hd_cases].
      { subst d. simpl. auto. }
      destruct Hd_cases as [Hd3 | Hd_cases].
      { subst d. exfalso. vm_compute in Hdeven. discriminate. }
      destruct Hd_cases as [Hd4 | Hd_cases].
      { subst d. simpl. auto. }
      destruct Hd_cases as [Hd5 | Hd_cases].
      { subst d. exfalso. vm_compute in Hdeven. discriminate. }
      destruct Hd_cases as [Hd6 | Hd_cases].
      { subst d. simpl. auto. }
      destruct Hd_cases as [Hd7 | Hd_cases].
      { subst d. exfalso. vm_compute in Hdeven. discriminate. }
      destruct Hd_cases as [Hd8 | Hd_cases].
      { subst d. simpl. auto. }
      assert (Hd9 : d = 9) by tauto.
      subst d. exfalso. vm_compute in Hdeven. discriminate.
  }
  pose proof H13 as Hprefix.
  unfold generate_prefix in Hprefix.
  destruct Hprefix as [Hrange Hprefix_eq].
  assert (Hi : i = b + 1) by lia.
  assert (Hout : output_l_2 = generate_prefix_list a (b + 1))
    by (subst i; exact Hprefix_eq).
  assert (Hspec : problem_163_spec a0 b0 output_l_2).
  {
    unfold problem_163_spec.
    split.
    - intro d.
      rewrite Hout.
      unfold generate_prefix_list.
      rewrite filter_In.
      split.
      + intros [Hin Hbool].
        apply andb_true_iff in Hbool as [Hlo Hhi].
        apply Z.leb_le in Hlo.
        apply Z.ltb_lt in Hhi.
        apply Hcand in Hin.
        destruct Hin as [_ [Hdlt Hdeven]].
        split.
        * unfold z_min, z_max in *.
          lia.
        * split; assumption.
      + intros [Hbounds [Hdlt Hdeven]].
        split.
        * apply Hcand.
          split.
          { unfold problem_163_pre, z_min, z_max in *; lia. }
          split; assumption.
        * apply andb_true_iff.
          split.
          { apply Z.leb_le. unfold z_min, z_max in *; lia. }
          { apply Z.ltb_lt. unfold z_min, z_max in *; lia. }
    - split.
      + rewrite Hout.
        unfold generate_prefix_list, digit_candidates.
        simpl.
        repeat match goal with
        | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
        | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
        end;
        repeat constructor;
        lia.
      + rewrite Hout.
        unfold generate_prefix_list, digit_candidates.
        simpl.
        repeat match goal with
        | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec0 x y); simpl
        | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec0 x y); simpl
        end;
        repeat constructor;
        simpl in *;
        try tauto;
        try lia.
  }
  Exists output_l_2.
  Exists capacity_2.
  Exists output_size_2.
  Exists data_2.
  split_pure_spatial.
  - cancel (IntArray.seg data_2 0 output_size_2 output_l_2).
    cancel (IntArray.undef_seg data_2 output_size_2 10).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2).
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try reflexivity;
      try lia;
      try exact Hspec.
Qed.
