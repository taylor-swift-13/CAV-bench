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
From SimpleC.EE.CAV.verify_20260610_233924v_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p011_string_xor.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_1_1 : p011_string_xor_entail_wit_1_1.
Proof.
  pre_process.
  Left.
  subst.
  sep_apply CharArray.undef_full_to_undef_seg.
  Exists (@nil Z).
  rewrite (CharArray.full_empty _ 0).
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> Zlength lb).
    cancel (CharArray.undef_seg retval 0 (Zlength lb + 1)).
    cancel (CharArray.full b_pre (Zlength lb + 1) (lb ++ 0 :: nil)).
    cancel ((( &( "n2" ) )) # Int  |-> Zlength lb).
    cancel (CharArray.full a_pre (Zlength la + 1) (la ++ 0 :: nil)).
    cancel ((( &( "n1" ) )) # Int  |-> Zlength la).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      unfold string_xor_result.
      split.
      * rewrite (Zlength_sublist 0 0 la) by lia.
        rewrite (Zlength_sublist 0 0 lb) by lia.
        rewrite Zlength_nil. simpl. reflexivity.
      * intros k Hk. rewrite Zlength_nil in Hk. lia.
    + dump_pre_spatial. intros k Hk. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_1_2 : p011_string_xor_entail_wit_1_2.
Proof.
  pre_process.
  Right.
  subst.
  sep_apply CharArray.undef_full_to_undef_seg.
  Exists (@nil Z).
  rewrite (CharArray.full_empty _ 0).
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> Zlength la).
    cancel (CharArray.undef_seg retval 0 (Zlength la + 1)).
    cancel (CharArray.full b_pre (Zlength lb + 1) (lb ++ 0 :: nil)).
    cancel ((( &( "n2" ) )) # Int  |-> Zlength lb).
    cancel (CharArray.full a_pre (Zlength la + 1) (la ++ 0 :: nil)).
    cancel ((( &( "n1" ) )) # Int  |-> Zlength la).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      unfold string_xor_result.
      split.
      * rewrite (Zlength_sublist 0 0 la) by lia.
        rewrite (Zlength_sublist 0 0 lb) by lia.
        rewrite Zlength_nil. simpl. reflexivity.
      * intros k Hk. rewrite Zlength_nil in Hk. lia.
    + dump_pre_spatial. intros k Hk. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  Exists (app out_l_2 (cons 48 nil)).
  split_pure_spatial.
  - cancel (CharArray.full output (i + 1) (app out_l_2 (cons 48 nil))).
    cancel (CharArray.undef_seg output (i + 1) (n + 1)).
    cancel (CharArray.full a_pre (na + 1) (app la (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app lb (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H8.
    + assert (Hz : Zlength (out_l_2 ++ 48 :: nil) = i + 1).
      { rewrite Zlength_app, Zlength_cons, Zlength_nil, H9; lia. }
      entailer!.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons 49 nil)).
  split_pure_spatial.
  - cancel (CharArray.full output (i + 1) (app out_l_2 (cons 49 nil))).
    cancel (CharArray.undef_seg output (i + 1) (n + 1)).
    cancel (CharArray.full a_pre (na + 1) (app la (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app lb (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H8.
    + assert (Hz : Zlength (out_l_2 ++ 49 :: nil) = i + 1).
      { rewrite Zlength_app, Zlength_cons, Zlength_nil, H9; lia. }
      entailer!.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_3 : p011_string_xor_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  Exists (app out_l_2 (cons 49 nil)).
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> nb).
    cancel (CharArray.full output (i + 1) (app out_l_2 (cons 49 nil))).
    cancel (CharArray.undef_seg output (i + 1) (nb + 1)).
    cancel (CharArray.full a_pre (na + 1) (app la (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app lb (cons 0 nil))).
  - repeat split; try lia.
    + rewrite Zlength_app; simpl; lia.
    + unfold string_xor_result in H11 |- *.
      destruct H11 as [Hlen Hxor].
      split.
      * rewrite !sublist_length by lia. rewrite Zlength_app. simpl. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i).
        -- rewrite Znth_app1 by lia.
           rewrite !Znth_sublist by lia.
           apply Hxor. lia.
        -- assert (k = i) by lia. subst k.
           rewrite Znth_app2 by lia. rewrite Zlength_app. simpl.
           replace (i - i) with 0 by lia. simpl.
           unfold xor_char.
           destruct (Z.eqb_spec (Znth i (app la (cons 0 nil)) 0) (Znth i (app lb (cons 0 nil)) 0)); lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. apply H12. lia.
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia. rewrite Zlength_app. simpl.
        replace (i - i) with 0 by lia. simpl. lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_4 : p011_string_xor_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  Exists (app out_l_2 (cons 49 nil)).
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> na).
    cancel (CharArray.full output (i + 1) (app out_l_2 (cons 49 nil))).
    cancel (CharArray.undef_seg output (i + 1) (na + 1)).
    cancel (CharArray.full a_pre (na + 1) (app la (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app lb (cons 0 nil))).
  - repeat split; try lia.
    + rewrite Zlength_app; simpl; lia.
    + unfold string_xor_result in H11 |- *.
      destruct H11 as [Hlen Hxor].
      split.
      * rewrite !sublist_length by lia. rewrite Zlength_app. simpl. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i).
        -- rewrite Znth_app1 by lia.
           rewrite !Znth_sublist by lia.
           apply Hxor. lia.
        -- assert (k = i) by lia. subst k.
           rewrite Znth_app2 by lia. rewrite Zlength_app. simpl.
           replace (i - i) with 0 by lia. simpl.
           unfold xor_char.
           destruct (Z.eqb_spec (Znth i (app la (cons 0 nil)) 0) (Znth i (app lb (cons 0 nil)) 0)); lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. apply H12. lia.
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia. rewrite Zlength_app. simpl.
        replace (i - i) with 0 by lia. simpl. lia.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  Exists out_l.
  rewrite (CharArray.undef_seg_empty output na).
  rewrite sepcon_emp_equiv.
  split_pure_spatial.
  - cancel (CharArray.full output (na + 1) (app out_l (cons 0 nil))).
    cancel (CharArray.full a_pre (na + 1) (app la (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app lb (cons 0 nil))).
  - split.
    + exact H10.
    + split.
      * unfold string_xor_result in H10 |- *.
        destruct H10 as [Hlen Hxor].
        split.
        -- rewrite sublist_same in Hlen by lia.
           rewrite Hlen. lia.
        -- intros k Hk.
           rewrite sublist_same in Hxor by lia.
           rewrite Znth_sublist in Hxor by lia.
           apply Hxor. lia.
      * intros k Hk. apply H11. rewrite H9 in Hk. exact Hk.
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  Exists out_l.
  rewrite (CharArray.undef_seg_empty output nb).
  rewrite sepcon_emp_equiv.
  split_pure_spatial.
  - cancel (CharArray.full output (nb + 1) (app out_l (cons 0 nil))).
    cancel (CharArray.full a_pre (na + 1) (app la (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app lb (cons 0 nil))).
  - split.
    + exact H10.
    + split.
      * unfold string_xor_result in H10 |- *.
        destruct H10 as [Hlen Hxor].
        split.
        -- rewrite sublist_same in Hlen by lia.
           rewrite Hlen. lia.
        -- intros k Hk.
           rewrite sublist_same in Hxor by lia.
           rewrite Znth_sublist in Hxor by lia.
           apply Hxor. lia.
      * intros k Hk. apply H11. rewrite H9 in Hk. exact Hk.
Qed.
