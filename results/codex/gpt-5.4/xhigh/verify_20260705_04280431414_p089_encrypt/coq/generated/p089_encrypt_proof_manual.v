Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260705_04280431414_p089_encrypt Require Import p089_encrypt_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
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
  pre_process.
  assert (Hrem :
    -26 < Z.rem (Znth i (l ++ 0 :: nil) 0 + 4 - 97) 26 < 26).
  {
    pose proof (Z.rem_bound_abs (Znth i (l ++ 0 :: nil) 0 + 4 - 97) 26) as Habs.
    specialize (Habs ltac:(lia)).
    apply Z.abs_lt in Habs.
    lia.
  }
  entailer!; lia.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_6 : p089_encrypt_safety_wit_6.
Proof.
  pre_process.
  assert (Hzi : 0 <= Znth i (l ++ 0 :: nil) 0 < 256).
  {
    rewrite app_Znth1 by (rewrite H2; lia).
    apply H4.
    rewrite H2; lia.
  }
  entailer!; lia.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_7 : p089_encrypt_safety_wit_7.
Proof.
  pre_process.
  assert (Hzi : 0 <= Znth i (l ++ 0 :: nil) 0 < 256).
  {
    rewrite app_Znth1 by (rewrite H2; lia).
    apply H4.
    rewrite H2; lia.
  }
  entailer!; lia.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_1 : p089_encrypt_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  change (Positional.sublist 0 0 l) with (@nil Z).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (((&( "n" ))) # Int |-> len).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      unfold p089_encrypt.problem_89_spec.
      simpl.
      constructor.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial.
      intros k [Hk0 Hklt].
      lia.
    + dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_2 : p089_encrypt_entail_wit_2.
Proof.
  pre_process.
  assert (Hcur : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  {
    rewrite app_Znth1 by (rewrite H3; lia).
    reflexivity.
  }
  assert (Hlower : 97 <= Znth i l 0 <= 122).
  {
    assert (Hlower_all :
      forall xs j,
        problem_89_pre xs ->
        ascii_range xs ->
        0 <= j < Zlength xs ->
        97 <= Znth j xs 0 <= 122).
    {
      induction xs as [|x xs IH]; intros j Hpre Hrange Hj.
      - simpl.
        rewrite Zlength_nil in Hj.
        lia.
      - simpl in Hpre.
        destruct Hpre as [Hx Hxs].
        destruct (Z.eq_dec j 0) as [-> | Hj0].
        + rewrite Znth0_cons.
          assert (Hxrange : 0 <= x < 256).
          { apply (Hrange 0). simpl. lia. }
          unfold is_lowercase_ascii in Hx.
          unfold ascii_of in Hx.
          rewrite nat_ascii_embedding in Hx.
          * change (nat_of_ascii "a"%char) with 97%nat in Hx.
            change (nat_of_ascii "z"%char) with 122%nat in Hx.
            destruct Hx as [Hx_lo Hx_hi].
            split.
            -- apply Nat2Z.inj_le in Hx_lo.
               rewrite Z2Nat.id in Hx_lo by lia.
               lia.
            -- apply Nat2Z.inj_le in Hx_hi.
               rewrite Z2Nat.id in Hx_hi by lia.
               lia.
          * change 256%nat with (Z.to_nat 256).
            apply Z2Nat.inj_lt; lia.
        + rewrite Znth_cons by lia.
          apply IH.
          * exact Hxs.
          * intros k Hk.
            replace (Znth k xs 0) with (Znth (k + 1) (x :: xs) 0).
            2: {
              rewrite Znth_cons by lia.
              replace (k + 1 - 1) with k by lia.
              reflexivity.
            }
            apply (Hrange (k + 1)).
            rewrite Zlength_cons.
            lia.
          * rewrite Zlength_cons in Hj.
            lia.
    }
    apply Hlower_all; try assumption.
    rewrite H3.
    lia.
  }
  set (enc_raw := ((Znth i (l ++ 0 :: nil) 0 + 4 - 97) % 26 + 97)).
  assert (Henc_bounds : 97 <= enc_raw <= 122).
  {
    subst enc_raw.
    rewrite Hcur.
    assert (Harg : 0 <= Znth i l 0 + 4 - 97) by lia.
    pose proof (Z.rem_bound_pos (Znth i l 0 + 4 - 97) 26 Harg ltac:(lia)) as Hrem.
    lia.
  }
  assert (Hsnb : signed_last_nbits enc_raw 8 = enc_raw).
  {
    apply signed_last_nbits_eq.
    - lia.
    - lia.
  }
  assert (Hsnb_nonzero : signed_last_nbits enc_raw 8 <> 0).
  {
    rewrite Hsnb.
    lia.
  }
  assert (Hascii_list :
    forall xs, list_ascii_of_string (string_of_list xs) = map ascii_of xs).
  {
    intros xs.
    induction xs as [|a xs IH].
    - reflexivity.
    - simpl.
      rewrite IH.
      reflexivity.
  }
  assert (Hchar_rel : char_relation (ascii_of (Znth i l 0)) (ascii_of enc_raw)).
  {
    subst enc_raw.
    rewrite Hcur.
    unfold char_relation, ascii_of.
    destruct (Z.eq_dec (Znth i l 0) 97) as [-> | Hneq97]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 98) as [-> | Hneq98]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 99) as [-> | Hneq99]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 100) as [-> | Hneq100]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 101) as [-> | Hneq101]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 102) as [-> | Hneq102]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 103) as [-> | Hneq103]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 104) as [-> | Hneq104]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 105) as [-> | Hneq105]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 106) as [-> | Hneq106]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 107) as [-> | Hneq107]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 108) as [-> | Hneq108]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 109) as [-> | Hneq109]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 110) as [-> | Hneq110]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 111) as [-> | Hneq111]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 112) as [-> | Hneq112]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 113) as [-> | Hneq113]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 114) as [-> | Hneq114]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 115) as [-> | Hneq115]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 116) as [-> | Hneq116]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 117) as [-> | Hneq117]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 118) as [-> | Hneq118]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 119) as [-> | Hneq119]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 120) as [-> | Hneq120]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 121) as [-> | Hneq121]; [vm_compute; reflexivity |].
    destruct (Z.eq_dec (Znth i l 0) 122) as [-> | Hneq122]; [vm_compute; reflexivity |].
    lia.
  }
  Exists (out_l_2 ++ signed_last_nbits enc_raw 8 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (out_l_2 ++ signed_last_nbits enc_raw 8 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, H8.
      lia.
    + dump_pre_spatial.
      unfold problem_89_spec in H9 |- *.
      repeat rewrite Hascii_list in H9 |- *.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by (rewrite H3; lia).
      rewrite map_app.
      rewrite map_app.
      simpl.
      apply Forall2_app.
      * exact H9.
      * constructor.
        -- rewrite Hsnb.
           exact Hchar_rel.
        -- constructor.
    + dump_pre_spatial; exact H10.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by (rewrite H8; lia).
        apply H11.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by (rewrite H8; lia).
        rewrite H8.
        replace (i - i) with 0 by lia.
        simpl.
        exact Hsnb_nonzero.
Qed.

Lemma proof_of_p089_encrypt_return_wit_1 : p089_encrypt_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  rewrite Hi in *.
  clear Hi.
  Exists out_l_2.
  rewrite (Length.sublist_self l len) in H9 by exact (eq_sym H3).
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (len + 1) (out_l_2 ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; exact H10.
    + dump_pre_spatial; exact H11.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial; exact H9.
Qed.
