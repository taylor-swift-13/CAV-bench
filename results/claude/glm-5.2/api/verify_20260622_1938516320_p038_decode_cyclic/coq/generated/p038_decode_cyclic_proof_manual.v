Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260622_1938516320_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p038_decode_cyclic.
Require Import p038_decode_cyclic_lib.
Require Import string_bridge.
Local Open Scope sac.

Lemma string_of_list_length : forall (l: list Z),
  String.length (string_of_list l) = Z.to_nat (Zlength l).
Proof.
  induction l.
  - reflexivity.
  - simpl. rewrite IHl. rewrite Zlength_cons.
    rewrite Z2Nat.inj_succ by (pose proof (Zlength_nonneg l); lia).
    reflexivity.
Qed.

Lemma get_char_string_of_list : forall (l: list Z) (n: nat),
  (n < String.length (string_of_list l))%nat ->
  get_char (string_of_list l) n = ascii_of (Znth (Z.of_nat n) l 0).
Proof.
  induction l; intros n Hn.
  - rewrite string_of_list_length in Hn. rewrite Zlength_nil in Hn. lia.
  - destruct n.
    + simpl. reflexivity.
    + assert (Hm : (n < String.length (string_of_list l))%nat).
      { rewrite string_of_list_length in Hn. rewrite string_of_list_length.
        rewrite Zlength_cons in *. lia. }
      pose proof (IHl n Hm) as IH.
      assert (Hpos : (Z.of_nat (S n) > 0)%Z) by lia.
      rewrite Znth_cons by exact Hpos.
      replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
      replace (get_char (string_of_list (a :: l)) (S n)) with (get_char (string_of_list l) n) by reflexivity.
      exact IH.
Qed.

Lemma decode_source_index_eq_nat : forall (len i : Z),
  0 <= len -> 0 <= i ->
  decode_source_index len i = Z.of_nat (decode_cyclic_source_index (Z.to_nat len) (Z.to_nat i)).
Proof.
  intros len i Hlen Hi.
  unfold decode_source_index, decode_cyclic_source_index, full_decode_len.
  assert (H3 : (0 < 3)%Z) by lia.
  assert (Hfull : Z.to_nat (len ÷ 3 * 3) = (Z.to_nat len / 3 * 3)%nat).
  { assert (Hqnn : (0 <= len ÷ 3)%Z) by (pose proof (Z.quot_pos len 3 Hlen H3); lia).
    assert (H3nn : (0 <= 3)%Z) by lia.
    pose proof (Z2Nat.inj_mul _ _ Hqnn H3nn) as Hmul.
    rewrite Hmul.
    assert (Hqd : Z.to_nat (len ÷ 3) = (Z.to_nat len / 3)%nat).
    { assert (Heq : len ÷ 3 = len / 3).
      { pose proof (Z.quot_rem' len 3) as Hqr.
        assert (Hdm : len = 3 * (len / 3) + len mod 3) by (apply Z.div_mod; lia).
        pose proof (Z.rem_mod_nonneg len 3 Hlen H3) as Hrm.
        lia. }
      rewrite Heq. apply Z2Nat.inj_div; [exact Hlen | lia]. }
    rewrite Hqd. reflexivity. }
  assert (Hltb : Z.ltb i (len ÷ 3 * 3) = (Z.to_nat i <? (Z.to_nat len / 3 * 3)%nat)%nat).
  { rewrite Z.ltb_lt. rewrite Nat.ltb_lt.
    rewrite Z2Nat.inj_lt by lia.
    rewrite Hfull. reflexivity. }
  rewrite Hltb.
  destruct (Z.to_nat i <? (Z.to_nat len / 3 * 3)%nat)%nat.
  - assert (Hi1 : (0 <= i + 1)%Z) by lia.
    pose proof (Z.rem_mod_nonneg (i + 1) 3 Hi1 H3) as Hrm.
    assert (Hrem_nat : Z.to_nat (Z.rem (i + 1) 3) = (Z.to_nat (i + 1) mod 3)%nat).
    { rewrite Hrm. rewrite Z2Nat.inj_mod; [lia | lia]. }
    assert (Hadd : Z.to_nat (i + 1) = (Z.to_nat i + 1)%nat).
    { rewrite Z.add_1_r. rewrite Z2Nat.inj_add; [reflexivity | lia | lia]. }
    assert (Heqb : Z.eqb (Z.rem (i + 1) 3) 1 = ((Z.to_nat (i + 1) mod 3 =? 1)%nat)).
    { rewrite Z.eqb_eq. rewrite Nat.eqb_eq.
      rewrite Z2Nat.inj_eq.
      rewrite <- Hrem_nat. rewrite Hadd.
      destruct ((Z.to_nat i + 1 mod 3 =? 1)%nat); reflexivity. }
    rewrite Heqb. rewrite Hadd.
    destruct ((Z.to_nat i + 1 mod 3 =? 1)%nat).
    + rewrite Z2Nat.inj_add by lia. rewrite Z2Nat.inj_add by lia. reflexivity.
    + rewrite Z2Nat.inj_add by lia.
      assert (Hi_pos : (0 < i)%Z).
      { destruct (Z.eq_dec i 0). subst. simpl. reflexivity. lia. }
      rewrite Z2Nat.inj_sub by lia. reflexivity.
  - reflexivity.
Qed.

Lemma proof_of_p038_decode_cyclic_safety_wit_3 : p038_decode_cyclic_safety_wit_3.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - pose proof (full_decode_len_nonneg len H3) as Hnn.
    pose proof (full_decode_len_le len H3) as Hle.
    rewrite H1 in *. lia.
  - pose proof (full_decode_len_nonneg len H3) as Hnn.
    pose proof (full_decode_len_le len H3) as Hle.
    rewrite H1 in *. lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_1 : p038_decode_cyclic_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_2 (len + 1)).
  rewrite (CharArray.full_empty retval_2 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval_2 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; unfold full_decode_len; reflexivity.
    + dump_pre_spatial; pose proof (full_decode_len_nonneg len H1); lia.
    + dump_pre_spatial; pose proof (full_decode_len_le len H1); lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; intros k Hk; lia.
    + dump_pre_spatial; exact H.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_2 : p038_decode_cyclic_entail_wit_2.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial; exact H0.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial. apply decode_source_index_plus2; [exact H0 | exact H | exact H1].
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      apply bounds_i_plus_2; [exact H0 | exact H2 | exact H | exact H1].
    + dump_pre_spatial; exact H0.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial; exact H8.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_3 : p038_decode_cyclic_entail_wit_3.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial; exact H0.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial. apply decode_source_index_minus1; [exact H0 | exact H | exact H1].
    + dump_pre_spatial. apply bounds_i_minus_1; [exact H0 | exact H | exact H1].
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H0.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial; exact H8.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_4_1 : p038_decode_cyclic_entail_wit_4_1.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth (i + 2) (app l (cons 0 nil)) 0 :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (Znth (i + 2) (app l (cons 0 nil)) 0 :: nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H6. lia.
    + dump_pre_spatial.
      intros k Hk. destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia. apply H7. lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H6; lia).
        rewrite H6. rewrite Z.sub_diag. simpl.
        unfold decode_char. rewrite H8.
        rewrite Znth_app_cons0. reflexivity.
    + dump_pre_spatial; exact H9.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_4_2 : p038_decode_cyclic_entail_wit_4_2.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth (i - 1) (app l (cons 0 nil)) 0 :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (Znth (i - 1) (app l (cons 0 nil)) 0 :: nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H6. lia.
    + dump_pre_spatial.
      intros k Hk. destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia. apply H7. lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H6; lia).
        rewrite H6. rewrite Z.sub_diag. simpl.
        unfold decode_char. rewrite H8.
        rewrite Znth_app_cons0. reflexivity.
    + dump_pre_spatial; exact H9.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_4_3 : p038_decode_cyclic_entail_wit_4_3.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (app l (cons 0 nil)) 0 :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (Znth i (app l (cons 0 nil)) 0 :: nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H0.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H5. lia.
    + dump_pre_spatial.
      intros k Hk. destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia. apply H6. lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H5; lia).
        rewrite H5. rewrite Z.sub_diag. simpl.
        unfold decode_char.
        apply decode_source_index_id. exact H.
    + dump_pre_spatial; exact H8.
Qed.

Lemma proof_of_p038_decode_cyclic_return_wit_1 : p038_decode_cyclic_return_wit_1.
Proof.
  pre_process.
  Exists out_prefix.
  assert (Hi : i = len) by lia.
  rewrite Hi in *.
  rewrite CharArray.undef_seg_empty.
  sep_apply (CharArray.seg_to_full out 0 (len + 1) out_prefix).
  replace (out + 0 * sizeof(CHAR)) with out by lia.
  replace (len + 1 - 0) with (len + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_prefix (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial.
      intros k Hk.
      pose proof (H3 k Hk) as Hdec. unfold decode_char in Hdec.
      assert (Hsrc : 0 <= decode_source_index len k < len).
      { split.
        - unfold decode_source_index.
          destruct (Z.ltb k (full_decode_len len)) eqn:El.
            apply Z.ltb_lt in El.
            destruct (Z.eqb (Z.rem (k + 1) 3) 1).
            + pose proof (full_decode_len_nonneg len H1). pose proof (full_decode_len_le len H1).
              apply (bounds_i_plus_2 len k); lia.
            + lia.
          - apply Z.ltb_ge in El. lia.
        - unfold decode_source_index.
          destruct (Z.ltb k (full_decode_len len)) eqn:El.
            apply Z.ltb_lt in El.
            destruct (Z.eqb (Z.rem (k + 1) 3) 1).
            + pose proof (full_decode_len_le len H1).
              apply (bounds_i_plus_2 len k); lia.
            + lia.
          - apply Z.ltb_ge in El. lia. }
      rewrite Hdec. apply H5. exact Hsrc.
    + dump_pre_spatial. rewrite H2. reflexivity.
    + dump_pre_spatial.
      unfold problem_38_spec.
      rewrite !string_of_list_length.
      rewrite H2. rewrite Hlen0. split.
      * reflexivity.
      * intros n Hn.
        rewrite Nat2Z.inj_lt in Hn.
        rewrite Z2Nat.id in Hn by lia.
        pose proof (get_char_string_of_list out_prefix n) as Hgc1.
        2: { rewrite string_of_list_length. rewrite Hlen0. exact Hn. }
        pose proof (get_char_string_of_list l n) as Hgc2.
        2: { rewrite string_of_list_length. rewrite Hlen0. exact Hn. }
        rewrite Hgc1. rewrite Hgc2.
        f_equal.
        pose proof (H3 (Z.of_nat n)) as Hdec.
        2: { rewrite Hlen0 in Hn. lia. }
        unfold decode_char in Hdec.
        rewrite Hdec.
        pose proof (decode_source_index_eq_nat len (Z.of_nat n) H1) as Heq.
        2: { rewrite Hlen0 in Hn. lia. }
        rewrite Heq. f_equal.
Qed.
