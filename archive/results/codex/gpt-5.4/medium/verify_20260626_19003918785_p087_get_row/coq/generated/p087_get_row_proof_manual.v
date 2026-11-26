Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260626_19003918785_p087_get_row Require Import p087_get_row_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p087_get_row.
Local Open Scope sac.

Lemma proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Proof.
  unfold get_row_safety_wit_3.
  left.
  intros.
  pre_process.
  entailer!.
  - assert (0 <= Znth i sizes 0 /\ Znth i sizes 0 <= 100) as [Hsize_lo Hsize_hi].
    { apply PreH13. lia. }
    lia.
  - assert (0 <= Znth i sizes 0 /\ Znth i sizes 0 <= 100) as [Hsize_lo Hsize_hi].
    { apply PreH13. lia. }
    lia.
Qed.
