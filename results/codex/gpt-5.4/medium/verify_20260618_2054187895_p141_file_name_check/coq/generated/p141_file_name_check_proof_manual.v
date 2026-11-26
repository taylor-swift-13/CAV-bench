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
From SimpleC.EE.CAV.verify_20260618_2054187895_p141_file_name_check Require Import p141_file_name_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p141_file_name_check.
Local Open Scope sac.

Lemma proof_of_p141_file_name_check_safety_wit_141 : p141_file_name_check_safety_wit_141.
Proof.
  pre_process.
  prop_apply (valid_store_int (&("numdigit"))).
  Intros Hrange.
  split_pures.
  - dump_pre_spatial. firstorder lia.
  - dump_pre_spatial. firstorder lia.
Qed.

Lemma proof_of_p141_file_name_check_safety_wit_148 : p141_file_name_check_safety_wit_148.
Proof.
  pre_process.
  prop_apply (valid_store_int (&("numdot"))).
  Intros Hrange.
  split_pures.
  - dump_pre_spatial. firstorder lia.
  - dump_pre_spatial. firstorder lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_1 : p141_file_name_check_entail_wit_1_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: dump_pre_spatial;
      unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll,
        digit_count_upto, dot_count_upto, count_by_zb in *;
      simpl in *; try lia; try tauto.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: dump_pre_spatial;
      unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll,
        digit_count_upto, dot_count_upto, count_by_zb in *;
      simpl in *; try lia; try tauto.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: dump_pre_spatial;
      unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll,
        digit_count_upto, dot_count_upto, count_by_zb in *;
      simpl in *; try lia; try tauto.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: dump_pre_spatial;
      unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll,
        digit_count_upto, dot_count_upto, count_by_zb in *;
      simpl in *; try lia; try tauto.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: dump_pre_spatial;
      unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll,
        digit_count_upto, dot_count_upto, count_by_zb in *;
      simpl in *; try lia; try tauto.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_6 : p141_file_name_check_entail_wit_1_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: dump_pre_spatial;
      unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll,
        digit_count_upto, dot_count_upto, count_by_zb in *;
      simpl in *; try lia; try tauto.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_1 : p141_file_name_check_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_entail_wit_2_2 : p141_file_name_check_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_entail_wit_2_3 : p141_file_name_check_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_entail_wit_2_4 : p141_file_name_check_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_1 : p141_file_name_check_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_2 : p141_file_name_check_return_wit_2.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_3 : p141_file_name_check_return_wit_3.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_4 : p141_file_name_check_return_wit_4.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_5 : p141_file_name_check_return_wit_5.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_6 : p141_file_name_check_return_wit_6.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_7 : p141_file_name_check_return_wit_7.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_8 : p141_file_name_check_return_wit_8.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_9 : p141_file_name_check_return_wit_9.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_10 : p141_file_name_check_return_wit_10.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_11 : p141_file_name_check_return_wit_11.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_12 : p141_file_name_check_return_wit_12.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_13 : p141_file_name_check_return_wit_13.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_14 : p141_file_name_check_return_wit_14.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_15 : p141_file_name_check_return_wit_15.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_16 : p141_file_name_check_return_wit_16.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_17 : p141_file_name_check_return_wit_17.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_18 : p141_file_name_check_return_wit_18.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_19 : p141_file_name_check_return_wit_19.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_20 : p141_file_name_check_return_wit_20.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_21 : p141_file_name_check_return_wit_21.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_22 : p141_file_name_check_return_wit_22.
Proof. Admitted. 

Lemma proof_of_p141_file_name_check_return_wit_23 : p141_file_name_check_return_wit_23.
Proof. Admitted. 
