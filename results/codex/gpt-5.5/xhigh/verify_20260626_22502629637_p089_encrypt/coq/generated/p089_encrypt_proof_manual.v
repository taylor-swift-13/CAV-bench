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
From SimpleC.EE.CAV.verify_20260626_22502629637_p089_encrypt Require Import p089_encrypt_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Lia.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p089_encrypt.
Local Open Scope sac.

Lemma proof_of_p089_encrypt_safety_wit_4 : p089_encrypt_safety_wit_4.
Proof.
  unfold p089_encrypt_safety_wit_4; intros; pre_process.
  assert (Hlower_lemma : forall xs j,
    problem_89_pre xs ->
    ascii_range xs ->
    0 <= j < Zlength xs ->
    97 <= Znth j xs 0 <= 122).
  {
    induction xs as [|a tl IH]; intros j Hpre Hrange Hj.
    - rewrite Zlength_nil in Hj; lia.
    - simpl in Hpre. destruct Hpre as [Ha Hpre_tail].
      rewrite Zlength_cons in Hj.
      destruct (Z.eq_dec j 0) as [-> | Hnz].
      + rewrite Znth0_cons.
        unfold ascii_range in Hrange.
        specialize (Hrange 0 ltac:(rewrite Zlength_cons; lia)).
        rewrite Znth0_cons in Hrange.
        unfold is_lowercase_ascii in Ha.
        unfold ascii_of in Ha.
        rewrite nat_ascii_embedding in Ha by lia.
        change (nat_of_ascii "a"%char) with 97%nat in Ha.
        change (nat_of_ascii "z"%char) with 122%nat in Ha.
        assert (Z.of_nat (Z.to_nat a) = a) by (apply Z2Nat.id; lia).
        lia.
      + rewrite Znth_cons by lia.
        apply IH.
        * exact Hpre_tail.
        * unfold ascii_range in *. intros k Hk.
          specialize (Hrange (k + 1)).
          rewrite Znth_cons in Hrange by lia.
          replace (k + 1 - 1) with k in Hrange by lia.
          apply Hrange.
          rewrite Zlength_cons; lia.
        * lia.
  }
  pose proof (Hlower_lemma l i H5 H6 ltac:(lia)) as Hlower.
  rewrite app_Znth1 by lia.
  entailer!.
  all: assert (Hrem : 0 <= Z.rem (Znth i l 0 + 4 - 97) 26 < 26)
    by (apply Z.rem_bound_pos; lia); lia.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_6 : p089_encrypt_safety_wit_6.
Proof.
  unfold p089_encrypt_safety_wit_6; intros; pre_process.
  assert (Hlower_lemma : forall xs j,
    problem_89_pre xs ->
    ascii_range xs ->
    0 <= j < Zlength xs ->
    97 <= Znth j xs 0 <= 122).
  {
    induction xs as [|a tl IH]; intros j Hpre Hrange Hj.
    - rewrite Zlength_nil in Hj; lia.
    - simpl in Hpre. destruct Hpre as [Ha Hpre_tail].
      rewrite Zlength_cons in Hj.
      destruct (Z.eq_dec j 0) as [-> | Hnz].
      + rewrite Znth0_cons.
        unfold ascii_range in Hrange.
        specialize (Hrange 0 ltac:(rewrite Zlength_cons; lia)).
        rewrite Znth0_cons in Hrange.
        unfold is_lowercase_ascii in Ha.
        unfold ascii_of in Ha.
        rewrite nat_ascii_embedding in Ha by lia.
        change (nat_of_ascii "a"%char) with 97%nat in Ha.
        change (nat_of_ascii "z"%char) with 122%nat in Ha.
        assert (Z.of_nat (Z.to_nat a) = a) by (apply Z2Nat.id; lia).
        lia.
      + rewrite Znth_cons by lia.
        apply IH.
        * exact Hpre_tail.
        * unfold ascii_range in *. intros k Hk.
          specialize (Hrange (k + 1)).
          rewrite Znth_cons in Hrange by lia.
          replace (k + 1 - 1) with k in Hrange by lia.
          apply Hrange.
          rewrite Zlength_cons; lia.
        * lia.
  }
  pose proof (Hlower_lemma l i H5 H6 ltac:(lia)) as Hlower.
  rewrite app_Znth1 by lia.
  entailer!.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_7 : p089_encrypt_safety_wit_7.
Proof.
  unfold p089_encrypt_safety_wit_7; intros; pre_process.
  assert (Hlower_lemma : forall xs j,
    problem_89_pre xs ->
    ascii_range xs ->
    0 <= j < Zlength xs ->
    97 <= Znth j xs 0 <= 122).
  {
    induction xs as [|a tl IH]; intros j Hpre Hrange Hj.
    - rewrite Zlength_nil in Hj; lia.
    - simpl in Hpre. destruct Hpre as [Ha Hpre_tail].
      rewrite Zlength_cons in Hj.
      destruct (Z.eq_dec j 0) as [-> | Hnz].
      + rewrite Znth0_cons.
        unfold ascii_range in Hrange.
        specialize (Hrange 0 ltac:(rewrite Zlength_cons; lia)).
        rewrite Znth0_cons in Hrange.
        unfold is_lowercase_ascii in Ha.
        unfold ascii_of in Ha.
        rewrite nat_ascii_embedding in Ha by lia.
        change (nat_of_ascii "a"%char) with 97%nat in Ha.
        change (nat_of_ascii "z"%char) with 122%nat in Ha.
        assert (Z.of_nat (Z.to_nat a) = a) by (apply Z2Nat.id; lia).
        lia.
      + rewrite Znth_cons by lia.
        apply IH.
        * exact Hpre_tail.
        * unfold ascii_range in *. intros k Hk.
          specialize (Hrange (k + 1)).
          rewrite Znth_cons in Hrange by lia.
          replace (k + 1 - 1) with k in Hrange by lia.
          apply Hrange.
          rewrite Zlength_cons; lia.
        * lia.
  }
  pose proof (Hlower_lemma l i H5 H6 ltac:(lia)) as Hlower.
  rewrite app_Znth1 by lia.
  entailer!.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_1 : p089_encrypt_entail_wit_1.
Proof.
  unfold p089_encrypt_entail_wit_1; intros; pre_process.
  subst retval_2.
  Exists nil.
  sep_apply (CharArray.undef_full_split_to_undef_seg retval 0 (len + 1)).
  rewrite (CharArray.undef_seg_empty retval 0).
  rewrite (CharArray.full_empty retval 0).
  entailer!.
  - unfold problem_89_spec.
    rewrite Zsublist_nil by lia.
    simpl; constructor.
  - lia.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_2 : p089_encrypt_entail_wit_2.
Proof.
  unfold p089_encrypt_entail_wit_2; intros; pre_process.
  assert (Hlower_lemma : forall xs j,
    problem_89_pre xs ->
    ascii_range xs ->
    0 <= j < Zlength xs ->
    97 <= Znth j xs 0 <= 122).
  {
    induction xs as [|a tl IH]; intros j Hpre Hrange Hj.
    - rewrite Zlength_nil in Hj; lia.
    - simpl in Hpre. destruct Hpre as [Ha Hpre_tail].
      rewrite Zlength_cons in Hj.
      destruct (Z.eq_dec j 0) as [-> | Hnz].
      + rewrite Znth0_cons.
        unfold ascii_range in Hrange.
        specialize (Hrange 0 ltac:(rewrite Zlength_cons; lia)).
        rewrite Znth0_cons in Hrange.
        unfold is_lowercase_ascii in Ha.
        unfold ascii_of in Ha.
        rewrite nat_ascii_embedding in Ha by lia.
        change (nat_of_ascii "a"%char) with 97%nat in Ha.
        change (nat_of_ascii "z"%char) with 122%nat in Ha.
        assert (Z.of_nat (Z.to_nat a) = a) by (apply Z2Nat.id; lia).
        lia.
      + rewrite Znth_cons by lia.
        apply IH.
        * exact Hpre_tail.
        * unfold ascii_range in *. intros k Hk.
          specialize (Hrange (k + 1)).
          rewrite Znth_cons in Hrange by lia.
          replace (k + 1 - 1) with k in Hrange by lia.
          apply Hrange.
          rewrite Zlength_cons; lia.
        * lia.
  }
  pose proof (Hlower_lemma l i H5 H6 ltac:(lia)) as Hlower.
  rewrite app_Znth1 by lia.
  unfold encrypt_char.
  entailer!.
  all: assert (Hrem : 0 <= Z.rem (Znth i l 0 + 4 - 97) 26 < 26)
    by (apply Z.rem_bound_pos; lia); lia.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_3 : p089_encrypt_entail_wit_3.
Proof.
  unfold p089_encrypt_entail_wit_3; intros; pre_process.
  Exists (out_l ++ w :: nil).
  entailer!.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + rewrite app_Znth1 by lia.
      apply H16; lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength out_l) with 0 by lia.
      rewrite Znth0_cons.
      lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + rewrite app_Znth1 by lia.
      apply H15; lia.
    + assert (k = i) by lia. subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength out_l) with 0 by lia.
      rewrite Znth0_cons.
      exact H1.
  - assert (Hlower_lemma : forall xs j,
      problem_89_pre xs ->
      ascii_range xs ->
      0 <= j < Zlength xs ->
      97 <= Znth j xs 0 <= 122).
    {
      induction xs as [|a tl IH]; intros j Hpre Hrange Hj.
      - rewrite Zlength_nil in Hj; lia.
      - simpl in Hpre. destruct Hpre as [Ha Hpre_tail].
        rewrite Zlength_cons in Hj.
        destruct (Z.eq_dec j 0) as [-> | Hnz].
        + rewrite Znth0_cons.
          unfold ascii_range in Hrange.
          specialize (Hrange 0 ltac:(rewrite Zlength_cons; lia)).
          rewrite Znth0_cons in Hrange.
          unfold is_lowercase_ascii in Ha.
          unfold ascii_of in Ha.
          rewrite nat_ascii_embedding in Ha by lia.
          change (nat_of_ascii "a"%char) with 97%nat in Ha.
          change (nat_of_ascii "z"%char) with 122%nat in Ha.
          assert (Z.of_nat (Z.to_nat a) = a) by (apply Z2Nat.id; lia).
          lia.
        + rewrite Znth_cons by lia.
          apply IH.
          * exact Hpre_tail.
          * unfold ascii_range in *. intros q Hq.
            specialize (Hrange (q + 1)).
            rewrite Znth_cons in Hrange by lia.
            replace (q + 1 - 1) with q in Hrange by lia.
            apply Hrange.
            rewrite Zlength_cons; lia.
          * lia.
    }
    pose proof (Hlower_lemma l i H9 H10 ltac:(lia)) as Hlower.
    unfold problem_89_spec in *.
    assert (Hsub : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    assert (Hmap : forall xs,
      list_ascii_of_string (string_of_list xs) = map ascii_of xs).
    {
      induction xs as [|a tl IH]; simpl; [reflexivity |].
      rewrite IH; reflexivity.
    }
    assert (Hchar : char_relation (ascii_of (Znth i l 0)) (ascii_of w)).
    {
      subst w.
      assert (Znth i l 0 = 97 \/ Znth i l 0 = 98 \/
              Znth i l 0 = 99 \/ Znth i l 0 = 100 \/
              Znth i l 0 = 101 \/ Znth i l 0 = 102 \/
              Znth i l 0 = 103 \/ Znth i l 0 = 104 \/
              Znth i l 0 = 105 \/ Znth i l 0 = 106 \/
              Znth i l 0 = 107 \/ Znth i l 0 = 108 \/
              Znth i l 0 = 109 \/ Znth i l 0 = 110 \/
              Znth i l 0 = 111 \/ Znth i l 0 = 112 \/
              Znth i l 0 = 113 \/ Znth i l 0 = 114 \/
              Znth i l 0 = 115 \/ Znth i l 0 = 116 \/
              Znth i l 0 = 117 \/ Znth i l 0 = 118 \/
              Znth i l 0 = 119 \/ Znth i l 0 = 120 \/
              Znth i l 0 = 121 \/ Znth i l 0 = 122) as Hcases by lia.
      repeat
        match goal with
        | H : _ \/ _ |- _ => destruct H as [H | H]
        | H : Znth i l 0 = _ |- _ => rewrite H; vm_compute; reflexivity
        end.
    }
    rewrite Hsub.
    rewrite !Hmap in H14.
    rewrite !Hmap.
    rewrite !map_app.
    simpl.
    apply Forall2_app; [exact H14 |].
    constructor; [exact Hchar | constructor].
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_5 : p089_encrypt_entail_wit_5.
Proof.
  unfold p089_encrypt_entail_wit_5; intros; pre_process.
  assert (Hi_len : i = len) by lia.
  rewrite Hi_len in *.
  rewrite (sublist_self l len) in H10 by lia.
  Exists out_l_2.
  entailer!.
Qed.
