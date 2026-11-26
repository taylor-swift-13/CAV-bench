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
From SimpleC.EE.CAV.verify_20260616_1610074388_p068_pluck Require Import p068_pluck_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p068_pluck.
Local Open Scope sac.

Lemma proof_of_p068_pluck_entail_wit_1 : p068_pluck_entail_wit_1.
Proof.
  pre_process.
  Left.
  Left.
  Right.
  Exists (@nil Z).
  Exists 0.
  Exists retval_2.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)).
    cancel (((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 2).
    cancel (IntArray.undef_seg retval_2 0 2).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold pluck_loop_state, pluck_prefix_result.
      split.
      * lia.
      * simpl.
        reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_1 : p068_pluck_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_p068_pluck_entail_wit_2_2 : p068_pluck_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p068_pluck_entail_wit_2_3 : p068_pluck_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p068_pluck_entail_wit_2_4 : p068_pluck_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_p068_pluck_entail_wit_2_5 : p068_pluck_entail_wit_2_5.
Proof. Admitted. 

Lemma proof_of_p068_pluck_return_wit_1 : p068_pluck_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p068_pluck_return_wit_2 : p068_pluck_return_wit_2.
Proof. Admitted. 
