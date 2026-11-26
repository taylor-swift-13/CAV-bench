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
From SimpleC.EE.CAV.proof_20260626_02422232589_p010_make_palindrome Require Import p010_make_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p010_make_palindrome.
Local Open Scope sac.

Lemma proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  intros k_2 Hk.
  destruct (Z_lt_ge_dec k_2 (i - start_pre)).
  - apply H13; lia.
  - assert (k_2 = i - start_pre) by lia.
    subst k_2.
    rewrite app_Znth1 in H by (rewrite H5; lia).
    rewrite app_Znth1 in H by (rewrite H5; lia).
    replace (start_pre + (i - start_pre)) with i by lia.
    replace (n_pre - 1 - (i - start_pre)) with j by lia.
    exact H.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Proof.
  pre_process.
  assert (Hpal : pal_suffix start_pre l).
  {
    unfold pal_suffix.
    split; [lia|].
    intros k Hk Hmid.
    rewrite H4 in Hk, Hmid.
    rewrite H4.
    apply H12.
    lia.
  }
  destruct Hpal as [Hpal_range Hpal_body].
  unfold CRules.derivable1, CRules.andp, CRules.orp, CRules.coq_prop.
  intros m Hm.
  left.
  repeat split; auto; try lia.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Proof.
  pre_process.
  assert (Hnotpal : ~ pal_suffix start_pre l).
  {
    intro Hpal.
    unfold pal_suffix in Hpal.
    destruct Hpal as [_ Hpal].
    assert (Hi_range : 0 <= i - start_pre < Zlength l - start_pre) by (rewrite H5; lia).
    assert (Hi_mid : i - start_pre < Zlength l - start_pre - 1 - (i - start_pre)) by (rewrite H5; lia).
    specialize (Hpal (i - start_pre) Hi_range Hi_mid).
    rewrite app_Znth1 in H by (rewrite H5; lia).
    rewrite app_Znth1 in H by (rewrite H5; lia).
    replace (start_pre + (i - start_pre)) with i in Hpal by lia.
    rewrite H5 in Hpal.
    replace (n_pre - 1 - (i - start_pre)) with j in Hpal by lia.
    apply H.
    exact Hpal.
  }
  unfold CRules.derivable1, CRules.andp, CRules.orp, CRules.coq_prop.
  intros m Hm.
  right.
  repeat split; auto.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof.
  pre_process.
  assert (Hpal : pal_suffix start_pre l).
  {
    unfold pal_suffix.
    split; [lia|].
    intros k Hk _.
    lia.
  }
  destruct Hpal as [Hpal_range Hpal_body].
  unfold CRules.derivable1, CRules.andp, CRules.orp, CRules.coq_prop.
  intros m Hm.
  left.
  repeat split; auto; try lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_16 : p010_make_palindrome_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_18 : p010_make_palindrome_safety_wit_18.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_2 : p010_make_palindrome_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_3_2 : p010_make_palindrome_entail_wit_3_2.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  entailer!.
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial; lia.
Qed.
