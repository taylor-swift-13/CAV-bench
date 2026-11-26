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
From SimpleC.EE.CAV.verify_20260620_17493314672_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p038_decode_cyclic string_bridge.
Local Open Scope sac.

Lemma proof_of_p038_decode_cyclic_safety_wit_3 : p038_decode_cyclic_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  all: assert (Hpos: 0 <= retval) by lia;
       assert (Hnz: 3 <> 0) by lia;
       pose proof (Z.mul_quot_le retval 3 Hpos Hnz) as Hb;
       rewrite Z.mul_comm in Hb; simpl in Hb; lia.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_1 : p038_decode_cyclic_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  entailer!.
  - sep_apply CharArray.undef_full_to_undef_seg.
    rewrite CharArray.full_empty.
    entailer!.
    rewrite H1; apply derivable1_refl.
  - intros k Hk; apply H2; lia.
  - intros Hlt; apply full_decode_len_pos in Hlt; lia.
  - apply full_decode_len_le; lia.
  - apply full_decode_len_nonneg; lia.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_2_1 : p038_decode_cyclic_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_p038_decode_cyclic_entail_wit_2_2 : p038_decode_cyclic_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p038_decode_cyclic_entail_wit_2_3 : p038_decode_cyclic_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p038_decode_cyclic_return_wit_1 : p038_decode_cyclic_return_wit_1.
Proof. Admitted. 

