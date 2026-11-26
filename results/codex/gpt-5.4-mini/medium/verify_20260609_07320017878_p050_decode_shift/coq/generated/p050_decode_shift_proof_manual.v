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
From SimpleC.EE.CAV.verify_20260609_07320017878_p050_decode_shift Require Import p050_decode_shift_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal char_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge p050_decode_shift.
Local Open Scope sac.

Lemma proof_of_encode_shift_safety_wit_4 : encode_shift_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - rewrite app_Znth1 by lia.
    pose proof (H5 i ltac:(rewrite H4; lia)) as Hpre.
    unfold lower_char in Hpre.
    destruct Hpre as [Hpre_lo Hpre_hi].
    destruct (Z_le_gt_dec (Znth i l 0) 117) as [Hle | Hgt].
    + rewrite Z.mod_small by lia.
      lia.
    + assert (Hdiv : Znth i l 0 + 5 - 97 = 26 + (Znth i l 0 - 118)) by lia.
      rewrite Hdiv.
      rewrite Z.add_mod by lia.
      rewrite Z.mod_small by lia.
      lia.
  - rewrite app_Znth1 by lia.
    pose proof (H5 i ltac:(rewrite H4; lia)) as Hpre.
    unfold lower_char in Hpre.
    destruct Hpre as [Hpre_lo Hpre_hi].
    destruct (Z_le_gt_dec (Znth i l 0) 117) as [Hle | Hgt].
    + rewrite Z.mod_small by lia.
      lia.
    + assert (Hdiv : Znth i l 0 + 5 - 97 = 26 + (Znth i l 0 - 118)) by lia.
      rewrite Hdiv.
      rewrite Z.add_mod by lia.
      rewrite Z.mod_small by lia.
      lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - rewrite app_Znth1 by lia.
    pose proof (H5 i ltac:(rewrite H4; lia)) as Hpre.
    unfold lower_char in Hpre.
    destruct Hpre as [Hpre_lo Hpre_hi].
    destruct (Z_le_gt_dec (Znth i l 0) 117) as [Hle | Hgt].
    + rewrite Z.mod_small by lia.
      lia.
    + assert (Hdiv : Znth i l 0 + 5 - 97 = 26 + (Znth i l 0 - 118)) by lia.
      rewrite Hdiv.
      rewrite Z.add_mod by lia.
      rewrite Z.mod_small by lia.
      lia.
  - rewrite app_Znth1 by lia.
    pose proof (H5 i ltac:(rewrite H4; lia)) as Hpre.
    unfold lower_char in Hpre.
    destruct Hpre as [Hpre_lo Hpre_hi].
    destruct (Z_le_gt_dec (Znth i l 0) 117) as [Hle | Hgt].
    + rewrite Z.mod_small by lia.
      lia.
    + assert (Hdiv : Znth i l 0 + 5 - 97 = 26 + (Znth i l 0 - 118)) by lia.
      rewrite Hdiv.
      rewrite Z.add_mod by lia.
      rewrite Z.mod_small by lia.
      lia.
Qed.

Lemma proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - rewrite app_Znth1 by lia.
    pose proof (H6 i ltac:(rewrite H4; lia)) as Hpre.
    unfold lower_char in Hpre.
    destruct Hpre as [Hpre_lo Hpre_hi].
    lia.
  - rewrite app_Znth1 by lia.
    pose proof (H6 i ltac:(rewrite H4; lia)) as Hpre.
    unfold lower_char in Hpre.
    destruct Hpre as [Hpre_lo Hpre_hi].
    lia.
Qed.

Lemma proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Proof.
  pre_process.
  exists (@nil Z).
  rewrite CharArray.full_empty.
  split_pures.
  - lia.
  - lia.
  - lia.
  - lia.
  - reflexivity.
  - intros k [Hk0 Hk1].
    lia.
  - exact H6.
  - lia.
  - apply CharArray.undef_full_to_undef_seg.
Qed.

Lemma proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Proof. Admitted. 

Lemma proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Proof. Admitted. 

Lemma proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Proof. Admitted. 

Lemma proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Proof. Admitted. 
