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
From SimpleC.EE.CAV.verify_20260625_2354092384_p051_remove_vowels Require Import p051_remove_vowels_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p051_remove_vowels.
Local Open Scope sac.

Lemma proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
    change (remove_vowels_prefix 0 l) with (@nil Z).
    rewrite (CharArray.full_empty retval 0).
    cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. lia.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold remove_vowels_prefix. simpl.
    rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_1 : p051_remove_vowels_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 111).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_2 : p051_remove_vowels_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 101).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_3 : p051_remove_vowels_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 85).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_4 : p051_remove_vowels_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 73).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_5 : p051_remove_vowels_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 65).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_6 : p051_remove_vowels_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 69).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_7 : p051_remove_vowels_entail_wit_2_7.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 79).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_8 : p051_remove_vowels_entail_wit_2_8.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 97).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_9 : p051_remove_vowels_entail_wit_2_9.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 105).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_10 : p051_remove_vowels_entail_wit_2_10.
Proof.
  pre_process.
  assert (Hzi : Znth i l 0 = 117).
  { rewrite <- H. rewrite app_Znth1; lia. }
  assert (Hremove_app_vowel : forall xs c,
    is_vowel c = true ->
    remove_vowels_list (xs ++ c :: nil) = remove_vowels_list xs).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_vowel.
    - reflexivity.
    - unfold is_vowel. rewrite Hzi. reflexivity. }
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_11 : p051_remove_vowels_entail_wit_2_11.
Proof.
  pre_process.
  assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1; lia. }
  assert (Hrange_i : 0 <= Znth i l 0 <= 127).
  { match goal with
    | Hcr : char_range l |- _ => unfold char_range in Hcr; apply Hcr; lia
    end. }
  assert (Hsigned : signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 = Znth i l 0).
  { rewrite Happ. rewrite signed_last_nbits_eq; lia. }
  assert (Hnonvowel : is_vowel (Znth i l 0) = false).
  { unfold is_vowel.
    repeat (apply Bool.orb_false_intro; [apply Z.eqb_neq; rewrite <- Happ; lia |]).
    apply Z.eqb_neq. rewrite <- Happ. lia. }
  assert (Hremove_app_nonvowel : forall xs c,
    is_vowel c = false ->
    remove_vowels_list (xs ++ c :: nil) = app (remove_vowels_list xs) (c :: nil)).
  { induction xs; intros c Hc; simpl.
    - rewrite Hc. reflexivity.
    - destruct (is_vowel a); simpl; rewrite IHxs by exact Hc; reflexivity. }
  assert (Hstep :
    remove_vowels_prefix (i + 1) l =
    app (remove_vowels_prefix i l) (Znth i l 0 :: nil)).
  { unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hremove_app_nonvowel by exact Hnonvowel.
    reflexivity. }
  rewrite Hsigned.
  rewrite Hstep.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (j + 1) (app (remove_vowels_prefix i l) (Znth i l 0 :: nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app_cons. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k j) as [Hkj | Hkj].
      * rewrite app_Znth1 by
          (match goal with
           | Hjlen : j = Zlength (remove_vowels_prefix i l) |- _ =>
               rewrite <- Hjlen; lia
           end).
        match goal with
        | Hpref_nonzero : forall k_2 : Z,
            0 <= k_2 < j -> Znth k_2 (remove_vowels_prefix i l) 0 <> 0 |- _ =>
            apply Hpref_nonzero; lia
        end.
      * assert (k = j) by lia. subst k.
        rewrite app_Znth2 by
          (match goal with
           | Hjlen : j = Zlength (remove_vowels_prefix i l) |- _ =>
               rewrite <- Hjlen; lia
           end).
        replace (j - Zlength (remove_vowels_prefix i l)) with 0 by
          (match goal with
           | Hjlen : j = Zlength (remove_vowels_prefix i l) |- _ =>
               rewrite <- Hjlen; lia
           end).
        simpl.
        match goal with
        | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3 : p051_remove_vowels_entail_wit_3.
Proof.
  pre_process.
  assert (Hi_len : i = len) by lia.
  subst i.
  assert (His_vowel_nat_ascii_of : forall c,
    0 <= c <= 127 ->
    is_vowel_nat (string_bridge.ascii_of c) = is_vowel c).
  { intros c Hrange.
    remember (Z.to_nat c) as n eqn:Hn.
    assert (Hn_le : (n <= 127)%nat) by lia.
    assert (Hc : c = Z.of_nat n) by lia.
    subst c.
    clear Hn Hrange.
    repeat (destruct n as [|n]; [vm_compute; reflexivity | simpl in Hn_le]).
    lia. }
  assert (Hremove_vowels_list_spec : forall xs,
    char_range xs ->
    string_bridge.string_of_list (remove_vowels_list xs) =
    filter_string (fun c => negb (is_vowel_nat c)) (string_bridge.string_of_list xs)).
  { induction xs as [| c rest IH]; intros Hrange; simpl.
    - reflexivity.
    - assert (Hc_range : 0 <= c <= 127).
      { unfold char_range in Hrange.
        specialize (Hrange 0).
        rewrite Znth0_cons in Hrange.
        apply Hrange.
        rewrite Zlength_cons.
        pose proof (Zlength_nonneg rest); lia. }
      assert (Hrest_range : char_range rest).
      { unfold char_range in *.
        intros k Hk.
        specialize (Hrange (k + 1)).
        rewrite Znth_cons in Hrange by lia.
        replace (k + 1 - 1) with k in Hrange by lia.
        apply Hrange.
        rewrite Zlength_cons. lia. }
      rewrite (His_vowel_nat_ascii_of c Hc_range).
      destruct (is_vowel c); simpl; rewrite IH by exact Hrest_range; reflexivity. }
  assert (Hproblem_spec : problem_51_spec l (remove_vowels_prefix len l)).
  { unfold problem_51_spec, remove_vowels_prefix.
    rewrite firstn_all2.
    - apply Hremove_vowels_list_spec; assumption.
    - rewrite Zlength_correct in H2. lia. }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p051_remove_vowels_return_wit_1 : p051_remove_vowels_return_wit_1.
Proof.
  pre_process.
  Exists (remove_vowels_prefix len l) j.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (j + 1) (remove_vowels_prefix len l ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.
