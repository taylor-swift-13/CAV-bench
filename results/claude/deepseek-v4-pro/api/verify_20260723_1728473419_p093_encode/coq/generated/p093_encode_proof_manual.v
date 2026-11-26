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
From SimpleC.EE.CAV.verify_20260723_1728473419_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p093_encode.
Local Open Scope sac.

Lemma proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - subst retval_2.
    sep_apply (CharArray.undef_full_to_undef_seg retval (len + 1)).
    cancel.
    eapply derivable1_trans.
    { refine (derivable1s_truep_intros emp (coq_prop (0 = 0)) emp _ _).
      { refine (derivable1s_coq_prop_r (0 = 0) emp _); lia. }
      { apply derivable1_refl. } }
    { apply (proj2 (CharArray.full_empty retval 0)). }
  - split_pures; dump_pre_spatial;
    try (intros; lia);
    try reflexivity;
    try lia;
    try assumption.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Proof. Admitted.

Lemma proof_of_p093_encode_return_wit_1 : p093_encode_return_wit_1.
Proof. Admitted.