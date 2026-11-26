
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
From SimpleC.EE.CAV.verify_20260615_0318576759_p017_parse_music Require Import p017_parse_music_goal.
Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Local Open Scope sac.

Lemma proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Proof.
  pre_process.
  right.
  exists 0.
  exists (@nil Z).
  unfold p017_parse_music.music_prefix_output, p017_parse_music.music_prefix_state.
  simpl.
  subst retval_3 music_string_pre.
  assert (
    Hent :
      (IntArray.undef_full retval_2 (len + 1) **
       (CharArray.full orig (len + 1) (app l (cons 0 nil)) **
        (((( &( "n" ) )) # Int  |-> len) **
         (((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2) **
          (((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0) **
           ((( &( "music_string" ) )) # Ptr  |-> orig))))))
      |--
      (“ (0 <= 0) ” &&
       “ (0 <= len) ” &&
       “ (0 <= 0) ” &&
       “ (0 <= 5) ” &&
       “ ((@nil Z) = (@nil Z)) ” &&
       “ (0 = 0) ” &&
       “ (0 = Zlength((@nil Z))) ” &&
       “ (0 <= 0) ” &&
       “ (0 <= 0) ” &&
       “ (0 <> 1) ” &&
       “ (0 <> 2) ” &&
       “ (0 <> 4) ” &&
       ((( &( "music_string" ) )) # Ptr  |-> orig) **
       ((( &( "n" ) )) # Int  |-> len) **
       CharArray.full orig (len + 1) (app l (cons 0 nil)) **
       ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2) **
       ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0) **
       IntArray.seg retval_2 0 0 nil **
       IntArray.undef_seg retval_2 0 (len + 1))
  ).
  {
    rewrite IntArray.seg_empty.
    sep_apply IntArray.undef_full_to_undef_seg.
    entailer!.
  }
  specialize (Hent m).
  apply Hent.
  exact H11.
Qed.
