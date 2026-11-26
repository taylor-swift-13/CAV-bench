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
From SimpleC.EE.CAV.verify_20260707_00252831695_p007_filter_by_substring Require Import p007_filter_by_substring_goal.
From SimpleC.EE.CAV.verify_20260707_00252831695_p007_filter_by_substring Require Import p007_filter_by_substring_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p007_filter_by_substring.
Local Open Scope sac.

Lemma proof_of_filter_by_substring_entail_wit_1 : filter_by_substring_entail_wit_1.
Proof.
  aggressive_pre_process. Exists (@nil (@list Z)).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try assumption; try (dump_pre_spatial; lia); try (dump_pre_spatial; reflexivity); 
         try (simpl; reflexivity); try lia; try reflexivity;
         try (match goal with 
              | H : rows_well_formed_7 _ _ |- _ => 
                pose proof H as Htemp; unfold rows_well_formed_7 in Htemp; 
                destruct Htemp as [H1 H2]; assumption 
              end);
         try (match goal with 
              | H : rows_well_formed_7 _ _ |- _ => 
                pose proof H as Htemp; unfold rows_well_formed_7 in Htemp; 
                destruct Htemp as [H1 H2]; exact H2 
              end);
         try (unfold filter_substring_state_7, filter_substring_prefix_7; 
              split; [try lia | try (simpl; reflexivity)]).
Qed.

Lemma proof_of_filter_by_substring_entail_wit_2 : filter_by_substring_entail_wit_2. Proof. admit. Qed.
Lemma proof_of_filter_by_substring_entail_wit_3 : filter_by_substring_entail_wit_3. Proof. admit. Qed.
Lemma proof_of_filter_by_substring_entail_wit_5_1 : filter_by_substring_entail_wit_5_1. Proof. admit. Qed.
Lemma proof_of_filter_by_substring_entail_wit_5_2 : filter_by_substring_entail_wit_5_2. Proof. admit. Qed.
Lemma proof_of_filter_by_substring_return_wit_1 : filter_by_substring_return_wit_1. Proof. admit. Qed.
