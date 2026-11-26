Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Sorting.Permutation.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260628_14373320396_p129_minPath Require Import p129_minPath_goal.
From SimpleC.EE.CAV.verify_20260628_14373320396_p129_minPath Require Import p129_minPath_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p129_minPath.
Local Open Scope sac.

Lemma proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Proof.
  left; intros; entailer!; lia.
Qed.

Lemma proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Proof.
  right; intros.
  entailer!.
  unfold find_one_scan_state_129.
  repeat split; try lia.
  right.
  unfold no_one_before_129, scanned_before_129.
  intros r c Hscan.
  destruct Hscan as ((Hr0 & HrN) & (Hc0 & HcN) & [Hr_lt | (Hr_eq & Hc_lt)]).
  - lia.
  - subst r; lia.
Qed.

Lemma proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Proof.
  right; intros.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  assert (Hlen_i : Zlength (Znth i rows nil) = n_pre).
  {
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    apply PreH11; lia.
  }
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Proof.
  right; intros.
  entailer!.
  unfold find_one_scan_state_129, one_pos_z_129.
  repeat split; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Proof.
  right; intros.
  entailer!.
  unfold find_one_scan_state_129 in *.
  destruct PreH23 as (Hi & Hj & Hx & Hy & [Hone | Hnone]).
  - repeat split; try lia.
    left; exact Hone.
  - repeat split; try lia.
    right.
    unfold no_one_before_129, scanned_before_129 in *.
    intros r c Hscan.
    destruct Hscan as (Hr_rng & Hc_rng & [Hr_lt | (Hr_eq & Hc_lt)]).
    + apply Hnone.
      repeat split; try tauto.
    + assert (c < j \/ c = j) by lia.
      destruct H as [Hc_lt_j | ->].
      * apply Hnone.
        repeat split; try tauto.
      * subst r; exact PreH1.
Qed.
