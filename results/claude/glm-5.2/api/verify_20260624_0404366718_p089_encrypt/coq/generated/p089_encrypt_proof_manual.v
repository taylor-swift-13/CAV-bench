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
From SimpleC.EE.CAV.verify_20260624_0404366718_p089_encrypt Require Import p089_encrypt_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From compcert.lib Require Import Coqlib.
Require Import string_bridge.
Require Import p089_encrypt.
Close Scope char_scope.
Local Open Scope sac.

Lemma proof_of_p089_encrypt_safety_wit_4 : p089_encrypt_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (Z.rem_bound_abs (Znth i (app l (cons 0 nil)) 0 + 4 - 97) 26 ltac:(lia)) as Hrem.
    lia.
  - dump_pre_spatial.
    pose proof (Z.rem_bound_abs (Znth i (app l (cons 0 nil)) 0 + 4 - 97) 26 ltac:(lia)) as Hrem.
    lia.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_6 : p089_encrypt_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hzi : 0 <= i < Zlength l) by lia.
    rewrite (app_Znth1 0 l (cons 0 nil) i Hzi).
    assert (Hv : 0 <= Znth i l 0 < 256) by (apply H6; lia).
    lia.
  - dump_pre_spatial.
    assert (Hzi : 0 <= i < Zlength l) by lia.
    rewrite (app_Znth1 0 l (cons 0 nil) i Hzi).
    assert (Hv : 0 <= Znth i l 0 < 256) by (apply H6; lia).
    lia.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_7 : p089_encrypt_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hzi : 0 <= i < Zlength l) by lia.
    rewrite (app_Znth1 0 l (cons 0 nil) i Hzi).
    assert (Hv : 0 <= Znth i l 0 < 256) by (apply H6; lia).
    lia.
  - dump_pre_spatial.
    assert (Hzi : 0 <= i < Zlength l) by lia.
    rewrite (app_Znth1 0 l (cons 0 nil) i Hzi).
    assert (Hv : 0 <= Znth i l 0 < 256) by (apply H6; lia).
    lia.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_1 : p089_encrypt_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists nil nil l.
  split_pure_spatial.
  - entailer!.
    sep_apply CharArray.undef_full_to_undef_seg.
    rewrite CharArray.full_empty.
    split_pure_spatial.
    + cancel (CharArray.undef_seg retval 0 (len + 1)).
    + dump_pre_spatial. reflexivity.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. intros k Hk. exfalso. lia.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_2 : p089_encrypt_entail_wit_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hzlen.
  assert (Hzi : 0 <= i < Zlength l) by lia.
  rewrite (app_Znth1 0 l (cons 0 nil) i Hzi).
  assert (Hv : 0 <= Znth i l 0 < 256) by (apply H7; lia).
  assert (Henc_val : Z.rem (Znth i l 0 + 4 - 97) 26 + 97 = encrypt_char (Znth i l 0)).
  { unfold encrypt_char. reflexivity. }
  assert (Henc_range : 0 <= encrypt_char (Znth i l 0) < 128).
  { rewrite <- Henc_val.
    pose proof (Z.rem_bound_abs (Znth i l 0 + 4 - 97) 26 ltac:(lia)) as Hrem.
    lia. }
  assert (Hsigned : signed_last_nbits (encrypt_char (Znth i l 0)) 8 = encrypt_char (Znth i l 0)).
  { unfold signed_last_nbits.
    rewrite Z.mod_small by lia.
    destruct (zlt (encrypt_char (Znth i l 0)) (2 ^ (8 - 1))); [reflexivity|lia]. }
  rewrite Henc_val.
  rewrite Hsigned.
  Exists (app out_done_2 (cons (encrypt_char (Znth i l 0)) nil)).
  Exists (app in_done_2 (cons (Znth i l 0) nil)).
  Exists (tl in_rest_2).
  split_pure_spatial.
  - cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_done_2 (cons (encrypt_char (Znth i l 0)) nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      destruct in_rest_2 as [|h t].
      * exfalso.
        rewrite app_nil_r in H9.
        rewrite H9 in H5.
        rewrite H10 in H5.
        lia.
      * assert (Heq : Znth i l 0 = h).
        { rewrite H9.
          assert (Hcond : i >= Zlength in_done_2) by (rewrite H10; lia).
          rewrite (app_Znth2 0 in_done_2 (h :: t) i Hcond).
          rewrite H10. replace (i - i) with 0 by lia. simpl. reflexivity. }
        rewrite Heq.
        rewrite <- app_assoc.
        simpl.
        exact H9.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_dec k i) as [Hki | Hkg].
      * assert (Hk1 : 0 <= k < Zlength out_done_2) by (rewrite H11; lia).
        rewrite (app_Znth1 0 out_done_2 _ k Hk1).
        assert (Hk2 : 0 <= k < Zlength in_done_2) by (rewrite H10; lia).
        rewrite (app_Znth1 0 in_done_2 _ k Hk2).
        apply H12. lia.
      * assert (k = i) by lia. subst k.
        assert (Hc1 : i >= Zlength out_done_2) by (rewrite H11; lia).
        rewrite (app_Znth2 0 out_done_2 _ i Hc1).
        rewrite H11. replace (i - i) with 0 by lia. simpl.
        assert (Hc2 : i >= Zlength in_done_2) by (rewrite H10; lia).
        rewrite (app_Znth2 0 in_done_2 _ i Hc2).
        rewrite H10. replace (i - i) with 0 by lia. simpl.
        reflexivity.
Qed.

Lemma proof_of_p089_encrypt_return_wit_1 : p089_encrypt_return_wit_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hzlen.
  Exists out_done.
  assert (Hi : i = len) by lia.
  assert (HZl_in : Zlength in_done = len) by (rewrite H10; exact Hi).
  assert (HZl_out : Zlength out_done = len) by (rewrite H11; exact Hi).
  subst i.
  assert (Hin_rest_nil : in_rest = nil).
  { pose proof (Zlength_app in_done in_rest) as Hlapp.
    rewrite <- H9 in Hlapp.
    rewrite H5 in Hlapp.
    rewrite HZl_in in Hlapp.
    assert (HZrest : Zlength in_rest = 0) by lia.
    pose proof (Zlength_nonneg in_rest) as Hnn.
    destruct in_rest.
    - reflexivity.
    - rewrite !Zlength_correct in HZrest, Hnn. simpl in HZrest, Hnn. lia. }
  rewrite Hin_rest_nil in H9.
  rewrite app_nil_r in H9.
  rewrite HZl_in.
  rewrite CharArray.undef_seg_empty.
  rewrite sepcon_emp_equiv.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (len + 1) (out_done ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hk' : 0 <= k < Zlength in_done) by (rewrite HZl_in; lia).
      rewrite (H12 k Hk').
      rewrite <- H9.
      unfold encrypt_char.
      pose proof (Z.rem_bound_abs (Znth k l 0 + 4 - 97) 26 ltac:(lia)) as Hrem.
      assert (0 <= Znth k l 0 < 256) by (apply H7; lia).
      assert (-26 < Z.rem (Znth k l 0 + 4 - 97) 26 < 26) by lia.
      lia.
    + dump_pre_spatial. exact HZl_out.
    + dump_pre_spatial.
      unfold problem_89_spec.
      assert (Hl2a : forall (l0 : list Z), list_ascii_of_string (string_of_list l0) = map ascii_of l0).
      { induction l0 as [|c rest IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
      assert (Hol2a : list_ascii_of_string (string_of_list out_done) = map ascii_of out_done) by apply Hl2a.
      rewrite (Hl2a l), Hol2a.
      assert (Henc_correct : forall c, 97 <= c <= 122 ->
        char_relation (ascii_of c) (ascii_of (encrypt_char c))).
      { intros c Hc.
        assert (Hcases : c = 97 \/ c = 98 \/ c = 99 \/ c = 100 \/ c = 101 \/
                         c = 102 \/ c = 103 \/ c = 104 \/ c = 105 \/ c = 106 \/
                         c = 107 \/ c = 108 \/ c = 109 \/ c = 110 \/ c = 111 \/
                         c = 112 \/ c = 113 \/ c = 114 \/ c = 115 \/ c = 116 \/
                         c = 117 \/ c = 118 \/ c = 119 \/ c = 120 \/ c = 121 \/
                         c = 122) by lia.
        repeat match goal with
        | H : _ \/ _ |- _ => destruct H as [H|H]; subst; compute; trivial
        end. }
      clear Hl2a Hol2a.
      assert (Hlen_eq : Zlength l = Zlength out_done) by lia.
      assert (Hforall : forall k, 0 <= k < Zlength l ->
        Znth k out_done 0 = encrypt_char (Znth k l 0)).
      { intros k0 Hk0.
        rewrite <- H9 in H12.
        apply H12.
        exact Hk0. }
      assert (Hlower : forall k, 0 <= k < Zlength l -> 97 <= Znth k l 0 <= 122).
      { intros k0 Hk0.
        unfold problem_89_pre in H6.
        revert Hk0 H6 H7.
        induction l as [|c rest IH]; intros H7 H6 Hk0.
        - rewrite Zlength_correct in Hk0. simpl in Hk0. lia.
        - simpl in H6. simpl in Hk0. destruct (Z.eq_dec k0 0) as [Hk0z | Hk0nz].
          + subst k0. simpl.
            destruct H6 as [Hc Hrest].
            unfold is_lowercase_ascii in Hc.
            assert (Hrange : 0 <= c < 256) by (apply H7; simpl; lia).
            assert (Hn : nat_of_ascii (ascii_of c) = Z.to_nat c).
            { unfold ascii_of. apply nat_ascii_embedding. lia. }
            lia.
          + assert (Hk0' : 0 <= k0 - 1 < Zlength rest) by (simpl in Hk0; lia).
            apply IH.
            * intros i Hi. simpl. assert (0 <= i + 1 < Zlength (c :: rest)) by (simpl; lia).
              specialize (H7 (i + 1) H0). simpl in H7.
              rewrite Znth_cons by lia. exact H7.
            * destruct H6 as [_ Hr]. exact Hr.
            * exact Hk0'. }
      revert out_done Hforall Hlower Hlen_eq.
      induction l as [|c rest IH]; intros out_done Hforall Hlower Hlen_eq.
      - destruct out_done as [|c' rest'].
        + constructor.
        + simpl in Hlen_eq. exfalso. lia.
      - destruct out_done as [|c' rest'].
        + simpl in Hlen_eq. exfalso. lia.
        + simpl. split.
          * assert (Hc' : c' = encrypt_char c) by (apply Hforall; simpl; lia).
            rewrite Hc'. apply Henc_correct. apply Hlower. simpl. lia.
          * apply IH.
            + intros k Hk. apply Hforall. simpl. lia.
            + intros k Hk. apply Hlower. simpl. lia.
            + simpl in Hlen_eq. lia.
Qed.
