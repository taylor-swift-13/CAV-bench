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
From SimpleC.EE.CAV.verify_20260614_13040016173_p130_tri Require Import p130_tri_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p130_tri.
Local Open Scope sac.

Lemma proof_of_p130_tri_safety_wit_14 : p130_tri_safety_wit_14.
Proof.
	pre_process.
	split_pures.
	- dump_pre_spatial.
	  rewrite (zdiv_equiv i 2) by lia.
	  assert (Hi_ne : i <> 2147483647) by (intro Heq; subst; simpl in H; discriminate).
	  assert (Hi_le : i <= 2147483646) by lia.
	  assert (Hq : i / 2 <= 1073741823) by (apply Zdiv_le_upper_bound; lia).
	  eapply Z.le_trans with (m := 1 + 1073741823).
	  + apply Z.add_le_mono_l. exact Hq.
	  + lia.
	- dump_pre_spatial.
	  rewrite (zdiv_equiv i 2) by lia.
	  assert (Hlow : 1 <= i / 2) by (apply Zdiv_le_lower_bound; lia).
	  eapply Z.le_trans with (m := 2).
	  + lia.
	  + replace 2 with (1 + 1) by lia.
	    apply Z.add_le_mono_l. exact Hlow.
Qed.
