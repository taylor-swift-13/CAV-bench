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
From SimpleC.EE.CAV.verify_20260704_00262825245_p051_remove_vowels Require Import p051_remove_vowels_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p051_remove_vowels.
Local Open Scope sac.

Lemma proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  split_pure_spatial.
  - simpl.
    cancel (((&("n"))) # Int |-> len).
    rewrite CharArray.full_empty.
    entailer!.
    apply CharArray.undef_full_to_undef_seg.
  - unfold remove_vowels_prefix.
    simpl.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2 : p051_remove_vowels_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - entailer!.
    + pose proof (H4 i) as Hi.
      assert (0 <= i < Zlength l) by lia.
      specialize (Hi H12).
      rewrite app_Znth1 by lia.
      lia.
    + pose proof (H4 i) as Hi.
      assert (0 <= i < Zlength l) by lia.
      specialize (Hi H12).
      rewrite app_Znth1 by lia.
      lia.
    + rewrite app_Znth1 by lia.
      reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_1 : p051_remove_vowels_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_2 : p051_remove_vowels_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_3 : p051_remove_vowels_entail_wit_3_3.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_4 : p051_remove_vowels_entail_wit_3_4.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_5 : p051_remove_vowels_entail_wit_3_5.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_6 : p051_remove_vowels_entail_wit_3_6.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_7 : p051_remove_vowels_entail_wit_3_7.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_8 : p051_remove_vowels_entail_wit_3_8.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_9 : p051_remove_vowels_entail_wit_3_9.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_10 : p051_remove_vowels_entail_wit_3_10.
Proof.
  pre_process.
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            remove_vowels_list (sublist 0 i l)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs, remove_vowels_list (app xs (c :: nil)) = remove_vowels_list xs).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - subst c; vm_compute; reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - rewrite Hprefix.
    entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_3_11 : p051_remove_vowels_entail_wit_3_11.
Proof.
  pre_process.
  assert (Hnotv : is_vowel c = false).
  {
    unfold is_vowel.
    repeat match goal with
    | |- context [Z.eqb ?x ?y] =>
        destruct (Z.eqb_spec x y); subst; try congruence
    end.
    reflexivity.
  }
  assert (Hprefix :
    remove_vowels_prefix (i + 1) l = app (remove_vowels_prefix i l) (c :: nil)).
  {
    assert (Hsplit :
      sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
            app (remove_vowels_list (sublist 0 i l)) (c :: nil)).
    rewrite Hsplit.
    match goal with
    | Hc : c = Znth i l 0 |- _ => rewrite <- Hc
    end.
    assert (Hfilter :
      forall xs,
        remove_vowels_list (app xs (c :: nil)) =
        app (remove_vowels_list xs) (c :: nil)).
    {
      intro xs.
      induction xs as [|x xs IH]; simpl.
      - rewrite Hnotv.
        reflexivity.
      - destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    }
    apply Hfilter.
  }
  split_pure_spatial.
  - rewrite Hprefix.
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app (remove_vowels_prefix i l) (c :: nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - rewrite Hprefix.
    entailer!.
    + intros idx Hidx.
      destruct (Z_lt_ge_dec idx j) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H24; lia.
      * assert (idx = j) by lia.
        subst idx.
        rewrite app_Znth2 by lia.
        replace (j - Zlength (remove_vowels_prefix i l)) with 0 by lia.
        rewrite Znth0_cons.
        assert (Hi : 0 <= i < len) by lia.
        specialize (H23 i Hi).
        rewrite <- H20 in H23.
        exact H23.
    + rewrite Zlength_app.
      rewrite Zlength_cons.
      rewrite Zlength_nil.
      lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_4 : p051_remove_vowels_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (((&("i"))) # Int |-> len).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app (remove_vowels_prefix len l) (cons 0 nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_return_wit_1 : p051_remove_vowels_return_wit_1.
Proof.
  pre_process.
  Exists (remove_vowels_prefix len l) j.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app (remove_vowels_prefix len l) (cons 0 nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - entailer!.
    assert (Hspec_core :
      forall s,
        char_range s ->
        string_of_list (remove_vowels_list s) =
        filter_string (fun c : ascii => negb (is_vowel_nat c)) (string_of_list s)).
    {
      intros s Hrange_s.
      induction s as [|a s IH].
      - reflexivity.
      - assert (Hhd : 0 <= a <= 127).
        {
          pose proof (Hrange_s 0) as Hhead.
          simpl in Hhead.
          assert (Hidx0 : 0 <= 0 < Zlength (a :: s)).
          {
            rewrite Zlength_cons.
            pose proof (Zlength_nonneg s).
            lia.
          }
          specialize (Hhead Hidx0).
          exact Hhead.
        }
        assert (Htl : char_range s).
        {
          intros k Hk.
          pose proof (Hrange_s (k + 1)) as Htail.
          assert (Hidx : 0 <= k + 1 < Zlength (a :: s)).
          {
            rewrite Zlength_cons.
            pose proof (Zlength_nonneg s).
            lia.
          }
          specialize (Htail Hidx).
          rewrite Znth_cons in Htail by lia.
          replace (k + 1 - 1) with k in Htail by lia.
          exact Htail.
        }
        simpl.
        specialize (IH Htl).
        assert (Hv : negb (is_vowel_nat (ascii_of a)) = negb (is_vowel a)).
        {
          remember (Z.to_nat a) as n eqn:Hn.
          assert (Ha : a = Z.of_nat n) by lia.
          subst a.
          assert (Hnlt : (n < 128)%nat) by lia.
          clear Hn.
          revert Hnlt.
          do 128 (
            destruct n as [|n];
            [intros _; vm_compute; reflexivity |]
          ).
          intros Hnlt.
          lia.
        }
        rewrite Hv.
        destruct (is_vowel a); simpl; rewrite IH; reflexivity.
    }
    unfold problem_51_spec, remove_vowels_prefix.
    rewrite <- H1.
    rewrite Zlength_correct.
    rewrite Nat2Z.id.
    rewrite firstn_all2 by lia.
    apply Hspec_core.
    match goal with
    | Hrange : char_range l |- _ => exact Hrange
    end.
Qed.
