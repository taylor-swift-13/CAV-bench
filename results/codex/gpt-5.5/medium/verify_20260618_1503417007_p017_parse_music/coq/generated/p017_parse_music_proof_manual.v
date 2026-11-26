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
From SimpleC.EE.CAV.verify_20260618_1503417007_p017_parse_music Require Import p017_parse_music_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p017_parse_music.
Local Open Scope sac.

Lemma proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  rewrite H4, H0.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 (len + 1)).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - change (Zlength (@nil Z)) with 0.
    cancel (IntArray.undef_seg retval_2 0 (len + 1)).
    cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
    cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( "music_string") # Ptr |-> orig).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | unfold music_prefix_state, music_prefix_output; simpl; reflexivity].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_1 : p017_parse_music_entail_wit_3_1.
Proof.
  pre_process.
  Exists output_l_2.
  assert (Hch32 : 32 = Znth i (l ++ 0 :: nil) 0) by (symmetry; exact H2).
  assert (Hstate0 : 0 = note_state_step state 32).
  { unfold note_state_step. reflexivity. }
  assert (Hout_same : output_l_2 = music_step_output output_l_2 state 32).
  {
    unfold music_step_output, music_final_output. simpl.
    destruct (Z.eqb_spec state 1); try lia.
    destruct (Z.eqb_spec state 2); try lia.
    destruct (Z.eqb_spec state 4); try lia.
    reflexivity.
  }
  assert (Hstep : 0 = music_prefix_state (i + 1) l /\
                  output_l_2 = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 32 0 output_l_2
             H11 H3 H4 H17 H18 Hch32 Hstate0 Hout_same).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_2 : p017_parse_music_entail_wit_3_2.
Proof.
  pre_process.
  Exists (app output_l_2 (1 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  change (Z.succ 0) with 1.
  assert (Hch32 : 32 = Znth i (l ++ 0 :: nil) 0) by (symmetry; exact H2).
  assert (Hstate0 : 0 = note_state_step state 32).
  { subst state. unfold note_state_step. reflexivity. }
  assert (Hout_app : app output_l_2 (1 :: nil) = music_step_output output_l_2 state 32).
  { subst state. unfold music_step_output, music_final_output. reflexivity. }
  assert (Hstep : 0 = music_prefix_state (i + 1) l /\
                  app output_l_2 (1 :: nil) = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 32 0 (app output_l_2 (1 :: nil))
             H11 H3 H4 H17 H18 Hch32 Hstate0 Hout_app).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (1 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
    cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (Zlength output_l_2 + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_3 : p017_parse_music_entail_wit_3_3.
Proof.
  pre_process.
  Exists (app output_l_2 (2 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  change (Z.succ 0) with 1.
  assert (Hch32 : 32 = Znth i (l ++ 0 :: nil) 0) by (symmetry; exact H1).
  assert (Hstate0 : 0 = note_state_step state 32).
  { subst state. unfold note_state_step. reflexivity. }
  assert (Hout_app : app output_l_2 (2 :: nil) = music_step_output output_l_2 state 32).
  { subst state. unfold music_step_output, music_final_output. reflexivity. }
  assert (Hstep : 0 = music_prefix_state (i + 1) l /\
                  app output_l_2 (2 :: nil) = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 32 0 (app output_l_2 (2 :: nil))
             H10 H2 H3 H16 H17 Hch32 Hstate0 Hout_app).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (2 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
    cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (Zlength output_l_2 + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_4 : p017_parse_music_entail_wit_3_4.
Proof.
  pre_process.
  Exists (app output_l_2 (4 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  change (Z.succ 0) with 1.
  assert (Hch32 : 32 = Znth i (l ++ 0 :: nil) 0) by (symmetry; exact H0).
  assert (Hstate0 : 0 = note_state_step state 32).
  { subst state. unfold note_state_step. reflexivity. }
  assert (Hout_app : app output_l_2 (4 :: nil) = music_step_output output_l_2 state 32).
  { subst state. unfold music_step_output, music_final_output. reflexivity. }
  assert (Hstep : 0 = music_prefix_state (i + 1) l /\
                  app output_l_2 (4 :: nil) = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 32 0 (app output_l_2 (4 :: nil))
             H9 H1 H2 H15 H16 Hch32 Hstate0 Hout_app).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (4 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
    cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (Zlength output_l_2 + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_5 : p017_parse_music_entail_wit_3_5.
Proof.
  pre_process.
  Exists output_l_2.
  assert (Hch : 111 = Znth i (l ++ 0 :: nil) 0) by (symmetry; exact H).
  assert (Hstate_new : 1 = note_state_step state 111).
  { subst state. unfold note_state_step. reflexivity. }
  assert (Hout_same : output_l_2 = music_step_output output_l_2 state 111).
  { unfold music_step_output. reflexivity. }
  assert (Hstep : 1 = music_prefix_state (i + 1) l /\
                  output_l_2 = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 111 1 output_l_2
             H10 H2 H3 H16 H17 Hch Hstate_new Hout_same).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_6 : p017_parse_music_entail_wit_3_6.
Proof.
  pre_process.
  Exists output_l_2.
  assert (Hch : 46 = Znth i (l ++ 0 :: nil) 0) by (symmetry; exact H).
  assert (Hstate_new : 3 = note_state_step state 46).
  { subst state. unfold note_state_step. reflexivity. }
  assert (Hout_same : output_l_2 = music_step_output output_l_2 state 46).
  { unfold music_step_output. reflexivity. }
  assert (Hstep : 3 = music_prefix_state (i + 1) l /\
                  output_l_2 = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 46 3 output_l_2
             H12 H4 H5 H18 H19 Hch Hstate_new Hout_same).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_7 : p017_parse_music_entail_wit_3_7.
Proof.
  pre_process.
  Exists output_l_2.
  assert (Hch : 124 = Znth i (l ++ 0 :: nil) 0) by (symmetry; exact H).
  assert (Hstate_new : 2 = note_state_step state 124).
  { subst state. unfold note_state_step. reflexivity. }
  assert (Hout_same : output_l_2 = music_step_output output_l_2 state 124).
  { unfold music_step_output. reflexivity. }
  assert (Hstep : 2 = music_prefix_state (i + 1) l /\
                  output_l_2 = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 124 2 output_l_2
             H12 H4 H5 H18 H19 Hch Hstate_new Hout_same).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_8 : p017_parse_music_entail_wit_3_8.
Proof.
  pre_process.
  Exists output_l_2.
  assert (Hch : 124 = Znth i (l ++ 0 :: nil) 0) by (symmetry; exact H).
  assert (Hstate_new : 4 = note_state_step state 124).
  { subst state. unfold note_state_step. reflexivity. }
  assert (Hout_same : output_l_2 = music_step_output output_l_2 state 124).
  { unfold music_step_output. reflexivity. }
  assert (Hstep : 4 = music_prefix_state (i + 1) l /\
                  output_l_2 = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 124 4 output_l_2
             H13 H5 H6 H19 H20 Hch Hstate_new Hout_same).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_9 : p017_parse_music_entail_wit_3_9.
Proof.
  pre_process.
  Exists output_l_2.
  set (ch := Znth i (l ++ 0 :: nil) 0).
  assert (Hch : ch = Znth i (l ++ 0 :: nil) 0) by reflexivity.
  assert (Hstate_new : 5 = note_state_step state ch).
  {
    subst state. subst ch. unfold note_state_step.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32); try lia.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 124); try lia.
    reflexivity.
  }
  assert (Hout_same : output_l_2 = music_step_output output_l_2 state ch).
  {
    subst ch. unfold music_step_output.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32); try lia.
    reflexivity.
  }
  assert (Hstep : 5 = music_prefix_state (i + 1) l /\
                  output_l_2 = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 ch 5 output_l_2
             H13 H5 H6 H19 H20 Hch Hstate_new Hout_same).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_10 : p017_parse_music_entail_wit_3_10.
Proof.
  pre_process.
  Exists output_l_2.
  set (ch := Znth i (l ++ 0 :: nil) 0).
  assert (Hch : ch = Znth i (l ++ 0 :: nil) 0) by reflexivity.
  assert (Hstate_new : 5 = note_state_step state ch).
  {
    subst state. subst ch. unfold note_state_step.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32); try lia.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 124); try lia.
    reflexivity.
  }
  assert (Hout_same : output_l_2 = music_step_output output_l_2 state ch).
  {
    subst ch. unfold music_step_output.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32); try lia.
    reflexivity.
  }
  assert (Hstep : 5 = music_prefix_state (i + 1) l /\
                  output_l_2 = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 ch 5 output_l_2
             H13 H5 H6 H19 H20 Hch Hstate_new Hout_same).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_11 : p017_parse_music_entail_wit_3_11.
Proof.
  pre_process.
  Exists output_l_2.
  set (ch := Znth i (l ++ 0 :: nil) 0).
  assert (Hch : ch = Znth i (l ++ 0 :: nil) 0) by reflexivity.
  assert (Hstate_new : 5 = note_state_step state ch).
  {
    subst state. subst ch. unfold note_state_step.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32); try lia.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 111); try lia.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 46); try lia.
    reflexivity.
  }
  assert (Hout_same : output_l_2 = music_step_output output_l_2 state ch).
  {
    subst ch. unfold music_step_output.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32); try lia.
    reflexivity.
  }
  assert (Hstep : 5 = music_prefix_state (i + 1) l /\
                  output_l_2 = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 ch 5 output_l_2
             H14 H6 H7 H20 H21 Hch Hstate_new Hout_same).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_12 : p017_parse_music_entail_wit_3_12.
Proof.
  pre_process.
  Exists output_l_2.
  set (ch := Znth i (l ++ 0 :: nil) 0).
  assert (Hch : ch = Znth i (l ++ 0 :: nil) 0) by reflexivity.
  assert (Hstate_new : 5 = note_state_step state ch).
  {
    subst ch. unfold note_state_step.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32); try lia.
    destruct (Z.eqb_spec state 0); try lia.
    destruct (Z.eqb_spec state 1); try lia.
    destruct (Z.eqb_spec state 3); try lia.
  }
  assert (Hout_same : output_l_2 = music_step_output output_l_2 state ch).
  {
    subst ch. unfold music_step_output.
    destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32); try lia.
    reflexivity.
  }
  assert (Hstep : 5 = music_prefix_state (i + 1) l /\
                  output_l_2 = music_prefix_output (i + 1) l).
  {
    exact (p017_music_prefix_step_resolved
             l len i state output_l_2 ch 5 output_l_2
             H12 H4 H5 H18 H19 Hch Hstate_new Hout_same).
  }
  destruct Hstep as [Hstate_step Houtput_step].
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hstate_step | exact Houtput_step].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_4 : p017_parse_music_entail_wit_4.
Proof.
  pre_process.
  assert (Hi_len : i = len) by lia.
  Exists output_l_2.
  subst i.
  split_pure_spatial.
  - cancel (&( "i") # Int |-> len).
    cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_5_1 : p017_parse_music_entail_wit_5_1.
Proof.
  pre_process.
  Exists (app output_l_2 (4 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  change (Z.succ 0) with 1.
  assert (Hfinal : app output_l_2 (4 :: nil) =
                   music_final_output (music_prefix_output len l) (music_prefix_state len l)).
  { rewrite <- H10. rewrite <- H1. subst state. unfold music_final_output. reflexivity. }
  assert (Hspec : problem_17_spec l (app output_l_2 (4 :: nil))).
  {
    unfold problem_17_spec.
    rewrite (p017_music_output_prefix_final l len H6).
    exact Hfinal.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (4 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
    cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (Zlength output_l_2 + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hfinal | exact Hspec].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_5_2 : p017_parse_music_entail_wit_5_2.
Proof.
  pre_process.
  Exists (app output_l_2 (2 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  change (Z.succ 0) with 1.
  assert (Hfinal : app output_l_2 (2 :: nil) =
                   music_final_output (music_prefix_output len l) (music_prefix_state len l)).
  { rewrite <- H11. rewrite <- H2. subst state. unfold music_final_output. reflexivity. }
  assert (Hspec : problem_17_spec l (app output_l_2 (2 :: nil))).
  {
    unfold problem_17_spec.
    rewrite (p017_music_output_prefix_final l len H7).
    exact Hfinal.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (2 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
    cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (Zlength output_l_2 + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hfinal | exact Hspec].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_5_3 : p017_parse_music_entail_wit_5_3.
Proof.
  pre_process.
  Exists (app output_l_2 (1 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  change (Z.succ 0) with 1.
  assert (Hfinal : app output_l_2 (1 :: nil) =
                   music_final_output (music_prefix_output len l) (music_prefix_state len l)).
  { rewrite <- H12. rewrite <- H3. subst state. unfold music_final_output. reflexivity. }
  assert (Hspec : problem_17_spec l (app output_l_2 (1 :: nil))).
  {
    unfold problem_17_spec.
    rewrite (p017_music_output_prefix_final l len H8).
    exact Hfinal.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (1 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
    cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (Zlength output_l_2 + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hfinal | exact Hspec].
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_5_4 : p017_parse_music_entail_wit_5_4.
Proof.
  pre_process.
  Exists output_l_2.
  assert (Hfinal : output_l_2 =
                   music_final_output (music_prefix_output len l) (music_prefix_state len l)).
  {
    rewrite <- H11. rewrite <- H2.
    unfold music_final_output.
    destruct (Z.eqb_spec state 1); try lia.
    destruct (Z.eqb_spec state 2); try lia.
    destruct (Z.eqb_spec state 4); try lia.
    reflexivity.
  }
  assert (Hspec : problem_17_spec l output_l_2).
  {
    unfold problem_17_spec.
    rewrite (p017_music_output_prefix_final l len H7).
    exact Hfinal.
  }
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | exact Hfinal | exact Hspec].
Qed. 
