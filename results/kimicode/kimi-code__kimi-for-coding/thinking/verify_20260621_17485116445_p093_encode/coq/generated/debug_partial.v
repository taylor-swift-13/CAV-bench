Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260621_17485116445_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p093_encode.
Require Import string_bridge.
Local Open Scope sac.

Lemma proof_of_p093_encode_partial_solve_wit_1 : p093_encode_partial_solve_wit_1.
Proof.
  unfold p093_encode_partial_solve_wit_1.
  intros. unfold p093_encode_partial_solve_wit_1_aux.
  pre_process_default; try (entailer!; cancel; entailer!; lia).
  all: match goal with |- ?G => idtac G end.
Admitted.
