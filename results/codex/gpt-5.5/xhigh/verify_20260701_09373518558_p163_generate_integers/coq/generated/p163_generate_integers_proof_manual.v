Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260701_09373518558_p163_generate_integers Require Import p163_generate_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p163_generate_integers.
Local Open Scope sac.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Lemma proof_of_p163_generate_integers_entail_wit_1_1 : p163_generate_integers_entail_wit_1_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - rewrite H1.
    cancel ((( &( "m" ) )) # Int  |-> a0).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - split_pures.
    all: try dump_pre_spatial; unfold z_min, z_max, generate_bounds, problem_163_pre in *; try split; lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_1_2 : p163_generate_integers_entail_wit_1_2.
Proof.
  pre_process.
  Left.
  Exists 0.
  split_pure_spatial.
  - cancel ((( &( "m" ) )) # Int  |-> 0).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - split_pures.
    all: try dump_pre_spatial; unfold z_min, z_max, generate_bounds, problem_163_pre in *; try split; lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2_1 : p163_generate_integers_entail_wit_2_1.
Proof.
  pre_process.
  assert (p163_generate_prefix_list_empty_self :
    forall lo : Z, generate_prefix_list lo lo = nil).
  {
    intros lo.
    unfold generate_prefix_list, digit_candidates.
    simpl.
    destruct (lo <=? 2)%Z eqn:Hle2; destruct (2 <? lo)%Z eqn:Hlt2; simpl;
    destruct (lo <=? 4)%Z eqn:Hle4; destruct (4 <? lo)%Z eqn:Hlt4; simpl;
    destruct (lo <=? 6)%Z eqn:Hle6; destruct (6 <? lo)%Z eqn:Hlt6; simpl;
    destruct (lo <=? 8)%Z eqn:Hle8; destruct (8 <? lo)%Z eqn:Hlt8; simpl;
    try reflexivity;
    repeat match goal with
    | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
    | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
    end; lia.
  }
  subst m_2.
  Left.
  Exists (@nil Z) 0.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval 10).
  rewrite IntArray.seg_empty.
  split_pure_spatial.
  - cancel ((( &( "m" ) )) # Int  |-> 0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.undef_seg retval 0 10).
  - split_pures.
    all: try dump_pre_spatial; unfold z_min, z_max, generate_bounds, problem_163_pre in *; try split; try lia.
    rewrite p163_generate_prefix_list_empty_self; reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2_2 : p163_generate_integers_entail_wit_2_2.
Proof.
  pre_process.
  assert (p163_generate_prefix_list_empty_self :
    forall lo : Z, generate_prefix_list lo lo = nil).
  {
    intros lo.
    unfold generate_prefix_list, digit_candidates.
    simpl.
    destruct (lo <=? 2)%Z eqn:Hle2; destruct (2 <? lo)%Z eqn:Hlt2; simpl;
    destruct (lo <=? 4)%Z eqn:Hle4; destruct (4 <? lo)%Z eqn:Hlt4; simpl;
    destruct (lo <=? 6)%Z eqn:Hle6; destruct (6 <? lo)%Z eqn:Hlt6; simpl;
    destruct (lo <=? 8)%Z eqn:Hle8; destruct (8 <? lo)%Z eqn:Hlt8; simpl;
    try reflexivity;
    repeat match goal with
    | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
    | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
    end; lia.
  }
  Right.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval 10).
  rewrite IntArray.seg_empty.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.undef_seg retval 0 10).
  - split_pures.
    all: try dump_pre_spatial; unfold z_min, z_max, generate_bounds, problem_163_pre in *; try split; try lia.
    rewrite p163_generate_prefix_list_empty_self; reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3_1 : p163_generate_integers_entail_wit_3_1.
Proof.
  pre_process.
  assert (p163_even_digit_enum :
    forall i0 : Z, 0 < i0 -> i0 < 10 -> i0 mod 2 = 0 ->
    i0 = 2 \/ i0 = 4 \/ i0 = 6 \/ i0 = 8).
  {
    intros i0 Hpos Hlt Hmod.
    assert (i0 = 1 \/ i0 = 2 \/ i0 = 3 \/ i0 = 4 \/ i0 = 5 \/
            i0 = 6 \/ i0 = 7 \/ i0 = 8 \/ i0 = 9) as Hi by lia.
    destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
      cbv in Hmod; lia.
  }
  assert (p163_even_digit_enum_rem :
    forall i0 : Z, 0 < i0 -> i0 < 10 -> i0 % 2 = 0 ->
    i0 = 2 \/ i0 = 4 \/ i0 = 6 \/ i0 = 8).
  {
    intros i0 Hpos Hlt Hrem.
    apply p163_even_digit_enum; try lia.
    rewrite <- Zrem_Zmod_pos by lia.
    exact Hrem.
  }
  assert (p163_generate_prefix_list_append_even :
    forall lo i0 : Z,
      0 < lo ->
      lo <= i0 ->
      i0 < 10 ->
      i0 % 2 = 0 ->
      generate_prefix_list lo (i0 + 1) =
        generate_prefix_list lo i0 ++ [i0]).
  {
    intros lo i0 Hlo Hle Hlt Hmod.
    pose proof (p163_even_digit_enum_rem i0 ltac:(lia) Hlt Hmod) as Hi.
    destruct Hi as [-> | [-> | [-> | ->]]];
      unfold generate_prefix_list, digit_candidates;
      simpl;
      repeat match goal with
      | |- context[(?a <=? ?b)] => destruct (a <=? b) eqn:?; simpl in *
      | |- context[(?a <? ?b)] => destruct (a <? b) eqn:?; simpl in *
      end;
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
      | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
      end;
      try reflexivity; lia.
  }
  assert (p163_generate_prefix_append_even :
    forall lo hi i0 : Z, forall output : list Z,
      0 < lo ->
      lo <= i0 ->
      i0 <= hi ->
      i0 < 10 ->
      i0 % 2 = 0 ->
      generate_prefix lo i0 hi output ->
      generate_prefix lo (i0 + 1) hi (output ++ [i0])).
  {
    intros lo hi i0 output Hlo Hlei Hihi Hlt Hmod Hprefix.
    unfold generate_prefix in *.
    destruct Hprefix as [Hbounds Houtput].
    split.
    - lia.
    - rewrite Houtput.
      symmetry.
      apply p163_generate_prefix_list_append_even; lia.
  }
  assert (p163_generate_prefix_length_lt4_before_even :
    forall lo hi i0 : Z, forall output : list Z,
      0 < lo ->
      lo <= i0 ->
      i0 < 10 ->
      i0 % 2 = 0 ->
      generate_prefix lo i0 hi output ->
      Zlength output < 4).
  {
    intros lo hi i0 output Hlo Hlei Hlt Hmod Hprefix.
    unfold generate_prefix in Hprefix.
    destruct Hprefix as [_ Houtput].
    rewrite Houtput.
    pose proof (p163_even_digit_enum_rem i0 ltac:(lia) Hlt Hmod) as Hi.
    destruct Hi as [-> | [-> | [-> | ->]]];
      unfold generate_prefix_list, digit_candidates;
      simpl;
      repeat match goal with
      | |- context[(?a <=? ?b)] => destruct (a <=? b) eqn:?; simpl in *
      | |- context[(?a <? ?b)] => destruct (a <? b) eqn:?; simpl in *
      end;
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
      | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
      end;
      repeat rewrite Zlength_cons;
      rewrite Zlength_nil;
      lia.
  }
  assert (Hprefix_len_lt4 : Zlength output_l_2 < 4).
  { eapply (p163_generate_prefix_length_lt4_before_even a b i output_l_2);
      [ lia
      | lia
      | lia
      | exact H
      | match goal with Hprefix : generate_prefix _ _ _ _ |- _ => exact Hprefix end ]. }
  Right.
  Exists (output_l_2 ++ i :: nil).
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ i :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) capacity).
  - split_pures.
    all: try dump_pre_spatial;
      unfold z_min, z_max in *;
      try (unfold generate_bounds in *; split; lia);
      try (unfold problem_163_pre in *; split; lia);
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia);
      try (eapply p163_generate_prefix_append_even; eauto; lia);
      lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3_2 : p163_generate_integers_entail_wit_3_2.
Proof.
  pre_process.
  assert (p163_even_digit_enum :
    forall i0 : Z, 0 < i0 -> i0 < 10 -> i0 mod 2 = 0 ->
    i0 = 2 \/ i0 = 4 \/ i0 = 6 \/ i0 = 8).
  {
    intros i0 Hpos Hlt Hmod.
    assert (i0 = 1 \/ i0 = 2 \/ i0 = 3 \/ i0 = 4 \/ i0 = 5 \/
            i0 = 6 \/ i0 = 7 \/ i0 = 8 \/ i0 = 9) as Hi by lia.
    destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
      cbv in Hmod; lia.
  }
  assert (p163_even_digit_enum_rem :
    forall i0 : Z, 0 < i0 -> i0 < 10 -> i0 % 2 = 0 ->
    i0 = 2 \/ i0 = 4 \/ i0 = 6 \/ i0 = 8).
  {
    intros i0 Hpos Hlt Hrem.
    apply p163_even_digit_enum; try lia.
    rewrite <- Zrem_Zmod_pos by lia.
    exact Hrem.
  }
  assert (p163_generate_prefix_list_append_even :
    forall lo i0 : Z,
      0 < lo ->
      lo <= i0 ->
      i0 < 10 ->
      i0 % 2 = 0 ->
      generate_prefix_list lo (i0 + 1) =
        generate_prefix_list lo i0 ++ [i0]).
  {
    intros lo i0 Hlo Hle Hlt Hmod.
    pose proof (p163_even_digit_enum_rem i0 ltac:(lia) Hlt Hmod) as Hi.
    destruct Hi as [-> | [-> | [-> | ->]]];
      unfold generate_prefix_list, digit_candidates;
      simpl;
      repeat match goal with
      | |- context[(?a <=? ?b)] => destruct (a <=? b) eqn:?; simpl in *
      | |- context[(?a <? ?b)] => destruct (a <? b) eqn:?; simpl in *
      end;
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
      | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
      end;
      try reflexivity; lia.
  }
  assert (p163_generate_prefix_append_even :
    forall lo hi i0 : Z, forall output : list Z,
      0 < lo ->
      lo <= i0 ->
      i0 <= hi ->
      i0 < 10 ->
      i0 % 2 = 0 ->
      generate_prefix lo i0 hi output ->
      generate_prefix lo (i0 + 1) hi (output ++ [i0])).
  {
    intros lo hi i0 output Hlo Hlei Hihi Hlt Hmod Hprefix.
    unfold generate_prefix in *.
    destruct Hprefix as [Hbounds Houtput].
    split.
    - lia.
    - rewrite Houtput.
      symmetry.
      apply p163_generate_prefix_list_append_even; lia.
  }
  assert (p163_generate_prefix_length_lt4_before_even :
    forall lo hi i0 : Z, forall output : list Z,
      0 < lo ->
      lo <= i0 ->
      i0 < 10 ->
      i0 % 2 = 0 ->
      generate_prefix lo i0 hi output ->
      Zlength output < 4).
  {
    intros lo hi i0 output Hlo Hlei Hlt Hmod Hprefix.
    unfold generate_prefix in Hprefix.
    destruct Hprefix as [_ Houtput].
    rewrite Houtput.
    pose proof (p163_even_digit_enum_rem i0 ltac:(lia) Hlt Hmod) as Hi.
    destruct Hi as [-> | [-> | [-> | ->]]];
      unfold generate_prefix_list, digit_candidates;
      simpl;
      repeat match goal with
      | |- context[(?a <=? ?b)] => destruct (a <=? b) eqn:?; simpl in *
      | |- context[(?a <? ?b)] => destruct (a <? b) eqn:?; simpl in *
      end;
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
      | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
      end;
      repeat rewrite Zlength_cons;
      rewrite Zlength_nil;
      lia.
  }
  subst m_2.
  assert (Hprefix_len_lt4 : Zlength output_l_2 < 4).
  { eapply (p163_generate_prefix_length_lt4_before_even a b i output_l_2);
      [ lia
      | lia
      | lia
      | exact H
      | match goal with Hprefix : generate_prefix _ _ _ _ |- _ => exact Hprefix end ]. }
  Left.
  Exists (output_l_2 ++ i :: nil) 0.
  split_pure_spatial.
  - cancel ((( &( "m" ) )) # Int  |-> 0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ i :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) capacity).
  - split_pures.
    all: try dump_pre_spatial;
      unfold z_min, z_max in *;
      try (unfold generate_bounds in *; split; lia);
      try (unfold problem_163_pre in *; split; lia);
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia);
      try (eapply p163_generate_prefix_append_even; eauto; lia);
      lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3_3 : p163_generate_integers_entail_wit_3_3.
Proof.
  pre_process.
  assert (p163_generate_prefix_list_skip_ge10 :
    forall lo i0 : Z,
      i0 >= 10 ->
      generate_prefix_list lo (i0 + 1) = generate_prefix_list lo i0).
  {
    intros lo i0 Hi.
    unfold generate_prefix_list, digit_candidates.
    simpl.
    repeat
      match goal with
      | |- context[(2 <? i0 + 1)] =>
          replace (2 <? i0 + 1) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(4 <? i0 + 1)] =>
          replace (4 <? i0 + 1) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(6 <? i0 + 1)] =>
          replace (6 <? i0 + 1) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(8 <? i0 + 1)] =>
          replace (8 <? i0 + 1) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(2 <? i0)] =>
          replace (2 <? i0) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(4 <? i0)] =>
          replace (4 <? i0) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(6 <? i0)] =>
          replace (6 <? i0) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(8 <? i0)] =>
          replace (8 <? i0) with true by (symmetry; apply Z.ltb_lt; lia)
      end.
    reflexivity.
  }
  assert (p163_generate_prefix_skip_ge10 :
    forall lo hi i0 : Z, forall output : list Z,
      i0 >= 10 ->
      i0 <= hi ->
      generate_prefix lo i0 hi output ->
      generate_prefix lo (i0 + 1) hi output).
  {
    intros lo hi i0 output Hge Hihi Hprefix.
    unfold generate_prefix in *.
    destruct Hprefix as [Hbounds Houtput].
    split.
    - lia.
    - rewrite Houtput.
      symmetry.
      apply p163_generate_prefix_list_skip_ge10.
      lia.
  }
  subst m_2.
  Left.
  Exists output_l_2 0.
  split_pure_spatial.
  - cancel ((( &( "m" ) )) # Int  |-> 0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size capacity).
  - split_pures.
    all: try dump_pre_spatial;
      unfold z_min, z_max in *;
      try (unfold generate_bounds in *; split; lia);
      try (unfold problem_163_pre in *; split; lia);
      try (eapply p163_generate_prefix_skip_ge10; eauto; lia);
      lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3_4 : p163_generate_integers_entail_wit_3_4.
Proof.
  pre_process.
  assert (p163_generate_prefix_list_skip_ge10 :
    forall lo i0 : Z,
      i0 >= 10 ->
      generate_prefix_list lo (i0 + 1) = generate_prefix_list lo i0).
  {
    intros lo i0 Hi.
    unfold generate_prefix_list, digit_candidates.
    simpl.
    repeat
      match goal with
      | |- context[(2 <? i0 + 1)] =>
          replace (2 <? i0 + 1) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(4 <? i0 + 1)] =>
          replace (4 <? i0 + 1) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(6 <? i0 + 1)] =>
          replace (6 <? i0 + 1) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(8 <? i0 + 1)] =>
          replace (8 <? i0 + 1) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(2 <? i0)] =>
          replace (2 <? i0) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(4 <? i0)] =>
          replace (4 <? i0) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(6 <? i0)] =>
          replace (6 <? i0) with true by (symmetry; apply Z.ltb_lt; lia)
      | |- context[(8 <? i0)] =>
          replace (8 <? i0) with true by (symmetry; apply Z.ltb_lt; lia)
      end.
    reflexivity.
  }
  assert (p163_generate_prefix_skip_ge10 :
    forall lo hi i0 : Z, forall output : list Z,
      i0 >= 10 ->
      i0 <= hi ->
      generate_prefix lo i0 hi output ->
      generate_prefix lo (i0 + 1) hi output).
  {
    intros lo hi i0 output Hge Hihi Hprefix.
    unfold generate_prefix in *.
    destruct Hprefix as [Hbounds Houtput].
    split.
    - lia.
    - rewrite Houtput.
      symmetry.
      apply p163_generate_prefix_list_skip_ge10.
      lia.
  }
  Right.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size capacity).
  - split_pures.
    all: try dump_pre_spatial;
      unfold z_min, z_max in *;
      try (unfold generate_bounds in *; split; lia);
      try (unfold problem_163_pre in *; split; lia);
      try (eapply p163_generate_prefix_skip_ge10; eauto; lia);
      lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3_5 : p163_generate_integers_entail_wit_3_5.
Proof.
  pre_process.
  assert (p163_odd_digit_enum :
    forall i0 : Z, 0 < i0 -> i0 < 10 -> i0 % 2 <> 0 ->
    i0 = 1 \/ i0 = 3 \/ i0 = 5 \/ i0 = 7 \/ i0 = 9).
  {
    intros i0 Hpos Hlt Hmod.
    assert (i0 = 1 \/ i0 = 2 \/ i0 = 3 \/ i0 = 4 \/ i0 = 5 \/
            i0 = 6 \/ i0 = 7 \/ i0 = 8 \/ i0 = 9) as Hi by lia.
    destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
      cbv in Hmod; tauto || lia.
  }
  assert (p163_generate_prefix_list_skip_odd :
    forall lo i0 : Z,
      0 < lo ->
      lo <= i0 ->
      i0 < 10 ->
      i0 % 2 <> 0 ->
      generate_prefix_list lo (i0 + 1) = generate_prefix_list lo i0).
  {
    intros lo i0 Hlo Hlei Hlt Hmod.
    pose proof (p163_odd_digit_enum i0 ltac:(lia) Hlt Hmod) as Hi.
    destruct Hi as [-> | [-> | [-> | [-> | ->]]]];
      unfold generate_prefix_list, digit_candidates;
      simpl;
      repeat match goal with
      | |- context[(?a <=? ?b)] => destruct (a <=? b) eqn:?; simpl in *
      | |- context[(?a <? ?b)] => destruct (a <? b) eqn:?; simpl in *
      end;
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
      | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
      end;
      try reflexivity; lia.
  }
  assert (p163_generate_prefix_skip_odd :
    forall lo hi i0 : Z, forall output : list Z,
      0 < lo ->
      lo <= i0 ->
      i0 <= hi ->
      i0 < 10 ->
      i0 % 2 <> 0 ->
      generate_prefix lo i0 hi output ->
      generate_prefix lo (i0 + 1) hi output).
  {
    intros lo hi i0 output Hlo Hlei Hihi Hlt Hmod Hprefix.
    unfold generate_prefix in *.
    destruct Hprefix as [Hbounds Houtput].
    split.
    - lia.
    - rewrite Houtput.
      symmetry.
      apply p163_generate_prefix_list_skip_odd; lia.
  }
  Right.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size capacity).
  - split_pures.
    all: try dump_pre_spatial;
      unfold z_min, z_max in *;
      try (unfold generate_bounds in *; split; lia);
      try (unfold problem_163_pre in *; split; lia);
      try (eapply p163_generate_prefix_skip_odd; eauto; lia);
      lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3_6 : p163_generate_integers_entail_wit_3_6.
Proof.
  pre_process.
  assert (p163_odd_digit_enum :
    forall i0 : Z, 0 < i0 -> i0 < 10 -> i0 % 2 <> 0 ->
    i0 = 1 \/ i0 = 3 \/ i0 = 5 \/ i0 = 7 \/ i0 = 9).
  {
    intros i0 Hpos Hlt Hmod.
    assert (i0 = 1 \/ i0 = 2 \/ i0 = 3 \/ i0 = 4 \/ i0 = 5 \/
            i0 = 6 \/ i0 = 7 \/ i0 = 8 \/ i0 = 9) as Hi by lia.
    destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
      cbv in Hmod; tauto || lia.
  }
  assert (p163_generate_prefix_list_skip_odd :
    forall lo i0 : Z,
      0 < lo ->
      lo <= i0 ->
      i0 < 10 ->
      i0 % 2 <> 0 ->
      generate_prefix_list lo (i0 + 1) = generate_prefix_list lo i0).
  {
    intros lo i0 Hlo Hlei Hlt Hmod.
    pose proof (p163_odd_digit_enum i0 ltac:(lia) Hlt Hmod) as Hi.
    destruct Hi as [-> | [-> | [-> | [-> | ->]]]];
      unfold generate_prefix_list, digit_candidates;
      simpl;
      repeat match goal with
      | |- context[(?a <=? ?b)] => destruct (a <=? b) eqn:?; simpl in *
      | |- context[(?a <? ?b)] => destruct (a <? b) eqn:?; simpl in *
      end;
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
      | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
      end;
      try reflexivity; lia.
  }
  assert (p163_generate_prefix_skip_odd :
    forall lo hi i0 : Z, forall output : list Z,
      0 < lo ->
      lo <= i0 ->
      i0 <= hi ->
      i0 < 10 ->
      i0 % 2 <> 0 ->
      generate_prefix lo i0 hi output ->
      generate_prefix lo (i0 + 1) hi output).
  {
    intros lo hi i0 output Hlo Hlei Hihi Hlt Hmod Hprefix.
    unfold generate_prefix in *.
    destruct Hprefix as [Hbounds Houtput].
    split.
    - lia.
    - rewrite Houtput.
      symmetry.
      apply p163_generate_prefix_list_skip_odd; lia.
  }
  subst m_2.
  Left.
  Exists output_l_2 0.
  split_pure_spatial.
  - cancel ((( &( "m" ) )) # Int  |-> 0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size capacity).
  - split_pures.
    all: try dump_pre_spatial;
      unfold z_min, z_max in *;
      try (unfold generate_bounds in *; split; lia);
      try (unfold problem_163_pre in *; split; lia);
      try (eapply p163_generate_prefix_skip_odd; eauto; lia);
      lia.
Qed.

Lemma proof_of_p163_generate_integers_return_wit_1 : p163_generate_integers_return_wit_1.
Proof.
  pre_process.
  assert (p163_even_digit_enum :
    forall i0 : Z, 0 < i0 -> i0 < 10 -> i0 mod 2 = 0 ->
    i0 = 2 \/ i0 = 4 \/ i0 = 6 \/ i0 = 8).
  {
    intros i0 Hpos Hlt Hmod.
    assert (i0 = 1 \/ i0 = 2 \/ i0 = 3 \/ i0 = 4 \/ i0 = 5 \/
            i0 = 6 \/ i0 = 7 \/ i0 = 8 \/ i0 = 9) as Hi by lia.
    destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
      cbv in Hmod; lia.
  }
  assert (p163_generate_list_problem_spec :
    forall a0 b0 lo hi : Z, forall output : list Z,
      lo = Z.min a0 b0 ->
      hi = Z.max a0 b0 ->
      0 < lo ->
      lo <= hi ->
      output = generate_list lo hi ->
      problem_163_spec a0 b0 output).
  {
    intros a0' b0' lo hi output Hloeq Hhieq Hlo Horder Houtput.
    subst output.
    unfold problem_163_spec.
    rewrite <- Hloeq.
    rewrite <- Hhieq.
    split.
    - intro d.
      unfold generate_list, generate_prefix_list, digit_candidates.
      rewrite filter_In.
      split.
      + intros [Hin Hfilter].
        apply andb_true_iff in Hfilter as [Hlo_d Hhi_d].
        apply Z.leb_le in Hlo_d.
        apply Z.ltb_lt in Hhi_d.
        simpl in Hin.
        destruct Hin as [<- | [<- | [<- | [<- | []]]]];
          repeat split; try lia; cbv; reflexivity.
      + intros [[Hlo_d Hhi_d] [Hdlt Hmod]].
        assert (0 < d) by lia.
        pose proof (p163_even_digit_enum d ltac:(lia) Hdlt Hmod) as Hd.
        destruct Hd as [Hd | [Hd | [Hd | Hd]]]; subst d;
          split.
        all: try (simpl; tauto).
        all: try (apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    - split.
      + unfold generate_list, generate_prefix_list, digit_candidates.
        simpl.
        repeat match goal with
        | |- context[((?a <=? ?b) && (?c <? ?d))] =>
            destruct ((a <=? b) && (c <? d)) eqn:?; simpl
        end; repeat constructor; lia.
      + unfold generate_list, generate_prefix_list, digit_candidates.
        simpl.
        repeat match goal with
        | |- context[((?a <=? ?b) && (?c <? ?d))] =>
            destruct ((a <=? b) && (c <? d)) eqn:?; simpl
        end; repeat constructor; simpl; lia.
  }
  assert (p163_generate_prefix_complete_problem_spec :
    forall a0 b0 lo hi i0 : Z, forall output : list Z,
      lo = Z.min a0 b0 ->
      hi = Z.max a0 b0 ->
      0 < lo ->
      lo <= hi ->
      i0 > hi ->
      i0 <= hi + 1 ->
      generate_prefix lo i0 hi output ->
      problem_163_spec a0 b0 output).
  {
    intros a0' b0' lo hi i0 output Hloeq Hhieq Hlo Horder Hgt Hle Hprefix.
    unfold generate_prefix in Hprefix.
    destruct Hprefix as [Hbounds Houtput].
    assert (Hi : i0 = hi + 1) by lia.
    eapply p163_generate_list_problem_spec; eauto.
    unfold generate_list.
    rewrite <- Hi.
    exact Houtput.
  }
  subst capacity_2.
  assert (Hret_spec : problem_163_spec a0 b0 output_l_2).
  { eapply (p163_generate_prefix_complete_problem_spec a0 b0 a b i output_l_2).
    - unfold z_min in *; eassumption.
    - unfold z_max in *; eassumption.
    - lia.
    - lia.
    - lia.
    - lia.
    - match goal with Hprefix : generate_prefix _ _ _ _ |- _ => exact Hprefix end. }
  Exists output_l_2 10 output_size_2 data_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2).
    cancel (IntArray.seg data_2 0 output_size_2 output_l_2).
    cancel (IntArray.undef_seg data_2 output_size_2 10).
  - split_pures.
    all: try dump_pre_spatial; try exact Hret_spec; unfold z_min, z_max in *;
      try (unfold generate_bounds in *; split; lia);
      try (unfold problem_163_pre in *; split; lia);
      lia.
Qed.

Lemma proof_of_p163_generate_integers_return_wit_2 : p163_generate_integers_return_wit_2.
Proof.
  pre_process.
  assert (p163_even_digit_enum :
    forall i0 : Z, 0 < i0 -> i0 < 10 -> i0 mod 2 = 0 ->
    i0 = 2 \/ i0 = 4 \/ i0 = 6 \/ i0 = 8).
  {
    intros i0 Hpos Hlt Hmod.
    assert (i0 = 1 \/ i0 = 2 \/ i0 = 3 \/ i0 = 4 \/ i0 = 5 \/
            i0 = 6 \/ i0 = 7 \/ i0 = 8 \/ i0 = 9) as Hi by lia.
    destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
      cbv in Hmod; lia.
  }
  assert (p163_generate_list_problem_spec :
    forall a0 b0 lo hi : Z, forall output : list Z,
      lo = Z.min a0 b0 ->
      hi = Z.max a0 b0 ->
      0 < lo ->
      lo <= hi ->
      output = generate_list lo hi ->
      problem_163_spec a0 b0 output).
  {
    intros a0' b0' lo hi output Hloeq Hhieq Hlo Horder Houtput.
    subst output.
    unfold problem_163_spec.
    rewrite <- Hloeq.
    rewrite <- Hhieq.
    split.
    - intro d.
      unfold generate_list, generate_prefix_list, digit_candidates.
      rewrite filter_In.
      split.
      + intros [Hin Hfilter].
        apply andb_true_iff in Hfilter as [Hlo_d Hhi_d].
        apply Z.leb_le in Hlo_d.
        apply Z.ltb_lt in Hhi_d.
        simpl in Hin.
        destruct Hin as [<- | [<- | [<- | [<- | []]]]];
          repeat split; try lia; cbv; reflexivity.
      + intros [[Hlo_d Hhi_d] [Hdlt Hmod]].
        assert (0 < d) by lia.
        pose proof (p163_even_digit_enum d ltac:(lia) Hdlt Hmod) as Hd.
        destruct Hd as [Hd | [Hd | [Hd | Hd]]]; subst d;
          split.
        all: try (simpl; tauto).
        all: try (apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    - split.
      + unfold generate_list, generate_prefix_list, digit_candidates.
        simpl.
        repeat match goal with
        | |- context[((?a <=? ?b) && (?c <? ?d))] =>
            destruct ((a <=? b) && (c <? d)) eqn:?; simpl
        end; repeat constructor; lia.
      + unfold generate_list, generate_prefix_list, digit_candidates.
        simpl.
        repeat match goal with
        | |- context[((?a <=? ?b) && (?c <? ?d))] =>
            destruct ((a <=? b) && (c <? d)) eqn:?; simpl
        end; repeat constructor; simpl; lia.
  }
  assert (p163_generate_prefix_complete_problem_spec :
    forall a0 b0 lo hi i0 : Z, forall output : list Z,
      lo = Z.min a0 b0 ->
      hi = Z.max a0 b0 ->
      0 < lo ->
      lo <= hi ->
      i0 > hi ->
      i0 <= hi + 1 ->
      generate_prefix lo i0 hi output ->
      problem_163_spec a0 b0 output).
  {
    intros a0' b0' lo hi i0 output Hloeq Hhieq Hlo Horder Hgt Hle Hprefix.
    unfold generate_prefix in Hprefix.
    destruct Hprefix as [Hbounds Houtput].
    assert (Hi : i0 = hi + 1) by lia.
    eapply p163_generate_list_problem_spec; eauto.
    unfold generate_list.
    rewrite <- Hi.
    exact Houtput.
  }
  subst capacity_2.
  assert (Hret_spec : problem_163_spec a0 b0 output_l_2).
  { eapply (p163_generate_prefix_complete_problem_spec a0 b0 a b i output_l_2).
    - unfold z_min in *; eassumption.
    - unfold z_max in *; eassumption.
    - lia.
    - lia.
    - lia.
    - lia.
    - match goal with Hprefix : generate_prefix _ _ _ _ |- _ => exact Hprefix end. }
  Exists output_l_2 10 output_size_2 data_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2).
    cancel (IntArray.seg data_2 0 output_size_2 output_l_2).
    cancel (IntArray.undef_seg data_2 output_size_2 10).
  - split_pures.
    all: try dump_pre_spatial; try exact Hret_spec; unfold z_min, z_max in *;
      try (unfold generate_bounds in *; split; lia);
      try (unfold problem_163_pre in *; split; lia);
      lia.
Qed.
