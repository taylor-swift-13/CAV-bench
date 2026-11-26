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
From SimpleC.EE.CAV.verify_20260720_085509v_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p093_encode.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p093_encode_entail_wit_2 : p093_encode_entail_wit_2.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (message_len + 1)).
  change (CharArray.seg retval 0 0 nil) with emp.
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (message_len + 1)).
    cancel ((( &( "n" ) )) # Int |-> message_len).
    cancel ((( &( "message" ) )) # Ptr |-> message_pre).
    cancel (CharArray.full message_pre (message_len + 1) (app message_chars (cons 0 nil))).
  - split_pures; try lia.
    intros k Hk.
    lia.
Qed.
