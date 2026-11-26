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
From SimpleC.EE.CAV.verify_20260617_16094928656_p010_make_palindrome Require Import p010_make_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p010_make_palindrome.
Local Open Scope sac.

Lemma proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold pal_suffix.
  intros [Hrange Hpal].
  rewrite H5 in *.
  pose proof (Hpal (BinInt.Z.sub i start_pre)) as Hm.
  assert
    (BinInt.Z.le BinNums.Z0 (BinInt.Z.sub i start_pre) /\
     BinInt.Z.lt (BinInt.Z.sub i start_pre) (BinInt.Z.sub n_pre start_pre))
    as Hk by lia.
  assert
    (BinInt.Z.lt (BinInt.Z.sub i start_pre)
       (BinInt.Z.sub
          (BinInt.Z.sub (BinInt.Z.sub n_pre start_pre) (BinNums.Zpos BinNums.xH))
          (BinInt.Z.sub i start_pre))) as Hmid by lia.
  specialize (Hm Hk Hmid).
  replace (BinInt.Z.add start_pre (BinInt.Z.sub i start_pre)) with i in Hm by lia.
  replace
    (BinInt.Z.sub (BinInt.Z.sub n_pre (BinNums.Zpos BinNums.xH))
       (BinInt.Z.sub i start_pre)) with j in Hm by lia.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  contradiction.
Qed.

Lemma proof_of_is_pal_suffix_entail_wit_3 : is_pal_suffix_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  intros k_2 Hk.
  destruct (Z_lt_ge_dec k_2 (BinInt.Z.sub i start_pre)) as [Hlt | Hge].
  - apply H13.
    lia.
  - assert (k_2 = BinInt.Z.sub i start_pre) by lia.
    subst k_2.
    replace (BinInt.Z.add start_pre (BinInt.Z.sub i start_pre)) with i by lia.
    replace
      (BinInt.Z.sub (BinInt.Z.sub n_pre (BinNums.Zpos BinNums.xH))
         (BinInt.Z.sub i start_pre)) with j by lia.
    exact H.
Qed.

Lemma proof_of_is_pal_suffix_entail_wit_4 : is_pal_suffix_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold pal_suffix.
  split; [lia |].
  intros k Hk Hmid.
  rewrite H4.
  apply H12.
  lia.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof.
  pre_process.
  left.
  entailer!.
  repeat split; auto.
  - rewrite H4.
    lia.
  - intros k Hk _.
    rewrite H4 in Hk.
    exfalso; lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Proof.
  pre_process.
  entailer!.
  assert (BinInt.Z.le BinNums.Z0 INT_MAX) as Hintmax by int_auto.
  pose proof
    (BinInt.Z.mul_quot_le INT_MAX (BinNums.Zpos (BinNums.xO BinNums.xH))
      Hintmax ltac:(discriminate)) as [_ Hq].
  lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_15 : p010_make_palindrome_safety_wit_15.
Proof.
  pre_process.
  entailer!.
  assert (BinInt.Z.le BinNums.Z0 INT_MAX) as Hintmax by int_auto.
  pose proof
    (BinInt.Z.mul_quot_le INT_MAX (BinNums.Zpos (BinNums.xO BinNums.xH))
      Hintmax ltac:(discriminate)) as [_ Hq].
  lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval ((len + best) + 1)).
  change (sublist 0 0 l) with (@nil Z).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 ((len + best) + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (0 :: nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_1_pure :
  p010_make_palindrome_partial_solve_wit_1_pure.
Proof.
  pre_process.
  entailer!.
  assert (BinInt.Z.lt BinNums.Z0 INT_MAX) as Hintmax by int_auto.
  pose proof
    (BinInt.Z.quot_lt INT_MAX (BinNums.Zpos (BinNums.xO BinNums.xH))
      Hintmax ltac:(lia)) as Hqlt.
  lia.
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_1_aux :
  p010_make_palindrome_partial_solve_wit_1_aux.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - assert (BinInt.Z.lt BinNums.Z0 INT_MAX) as Hintmax by int_auto.
    pose proof
      (BinInt.Z.quot_lt INT_MAX (BinNums.Zpos (BinNums.xO BinNums.xH))
        Hintmax ltac:(lia)) as Hqlt.
    split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_2_pure :
  p010_make_palindrome_partial_solve_wit_2_pure.
Proof.
  pre_process.
  entailer!.
  assert (BinInt.Z.lt BinNums.Z0 INT_MAX) as Hintmax by int_auto.
  pose proof
    (BinInt.Z.quot_lt INT_MAX (BinNums.Zpos (BinNums.xO BinNums.xH))
      Hintmax ltac:(lia)) as Hqlt.
  lia.
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_2_aux :
  p010_make_palindrome_partial_solve_wit_2_aux.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - assert (BinInt.Z.lt BinNums.Z0 INT_MAX) as Hintmax by int_auto.
    pose proof
      (BinInt.Z.quot_lt INT_MAX (BinNums.Zpos (BinNums.xO BinNums.xH))
        Hintmax ltac:(lia)) as Hqlt.
    split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_3_aux :
  p010_make_palindrome_partial_solve_wit_3_aux.
Proof.
  pre_process.
Qed.
