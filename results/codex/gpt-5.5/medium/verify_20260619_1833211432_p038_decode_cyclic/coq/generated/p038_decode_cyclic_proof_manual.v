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
From SimpleC.EE.CAV.verify_20260619_1833211432_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p038_decode_cyclic.
Local Open Scope sac.

Lemma proof_of_p038_decode_cyclic_safety_wit_3 : p038_decode_cyclic_safety_wit_3.
Proof.
  pre_process.
  unfold full_decode_len.
  split_pures.
  - dump_pre_spatial.
    subst retval.
    rewrite zdiv_equiv by lia.
    pose proof (Z.mod_pos_bound len 3 ltac:(lia)) as Hmod.
    pose proof (Z.div_mod len 3 ltac:(lia)) as Hdivmod.
    nia.
  - dump_pre_spatial.
    subst retval.
    rewrite zdiv_equiv by lia.
    pose proof (Z.div_pos len 3 ltac:(lia) ltac:(lia)) as Hdiv.
    nia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_1 : p038_decode_cyclic_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  subst retval.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_2 (len + 1)).
  rewrite CharArray.full_empty.
  unfold full_decode_len.
  repeat rewrite zdiv_equiv by lia.
  entailer!.
  - try rewrite zdiv_equiv by lia.
    pose proof (Z.mod_pos_bound len 3 ltac:(lia)) as Hmod.
    pose proof (Z.div_mod len 3 ltac:(lia)) as Hdivmod.
    nia.
  - try rewrite zdiv_equiv by lia.
    pose proof (Z.div_pos len 3 ltac:(lia) ltac:(lia)) as Hdiv.
    nia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_2 : p038_decode_cyclic_entail_wit_2.
Proof.
  pre_process.
  Exists out_l_2.
  unfold full_decode_len in H4.
  rewrite zdiv_equiv in H4 by lia.
  subst full.
  unfold decode_char, decode_source_index, full_decode_len.
  repeat rewrite zdiv_equiv by lia.
  entailer!.
  - destruct (Z.ltb_spec0 i (len / 3 * 3)); [|lia].
    replace ((i + 1) % 3 =? 1)%Z with true by
      (symmetry; apply Z.eqb_eq; exact H).
    reflexivity.
  - pose proof (Z.quot_rem (i + 1) 3 ltac:(lia)) as Hdivmod.
    rewrite H in Hdivmod.
    nia.
  - intros k Hk.
    rewrite H14 by exact Hk.
    unfold decode_char, decode_source_index, full_decode_len.
    rewrite zdiv_equiv by lia.
    reflexivity.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_3 : p038_decode_cyclic_entail_wit_3.
Proof.
  pre_process.
  Exists out_l_2.
  unfold full_decode_len in H4.
  rewrite zdiv_equiv in H4 by lia.
  subst full.
  unfold decode_char, decode_source_index, full_decode_len.
  repeat rewrite zdiv_equiv by lia.
  entailer!.
  - destruct (Z.ltb_spec0 i (len / 3 * 3)); [|lia].
    destruct (Z.eqb_spec ((i + 1) % 3) 1); [contradiction|].
    reflexivity.
  - destruct (Z.eq_dec i 0) as [Hi | Hi].
    + subst i. exfalso. apply H. rewrite Hi. reflexivity.
    + lia.
  - intros k Hk.
    rewrite H14 by exact Hk.
    unfold decode_char, decode_source_index, full_decode_len.
    rewrite zdiv_equiv by lia.
    reflexivity.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_4 : p038_decode_cyclic_entail_wit_4.
Proof.
  pre_process.
  Exists out_l_2.
  unfold full_decode_len in H3.
  rewrite zdiv_equiv in H3 by lia.
  subst full.
  unfold decode_char, decode_source_index, full_decode_len.
  repeat rewrite zdiv_equiv by lia.
  entailer!.
  - destruct (Z.ltb_spec0 i (len / 3 * 3)); [lia|reflexivity].
  - intros k Hk.
    rewrite H13 by exact Hk.
    unfold decode_char, decode_source_index, full_decode_len.
    rewrite zdiv_equiv by lia.
    reflexivity.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_5_1 : p038_decode_cyclic_entail_wit_5_1.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth (i + 2) (app l (cons 0 nil)) 0) nil)).
  entailer!.
  - intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength out_l_2) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      rewrite app_Znth1 by lia.
      apply H11; lia.
    + rewrite app_Znth1 by lia.
      apply H13; lia.
  - intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength out_l_2) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      rewrite app_Znth1 by lia.
      symmetry; exact H16.
    + rewrite app_Znth1 by lia.
      apply H12; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_5_2 : p038_decode_cyclic_entail_wit_5_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth (i - 1) (app l (cons 0 nil)) 0) nil)).
  entailer!.
  - intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength out_l_2) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      rewrite app_Znth1 by lia.
      apply H11; lia.
    + rewrite app_Znth1 by lia.
      apply H13; lia.
  - intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength out_l_2) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      rewrite app_Znth1 by lia.
      symmetry; exact H16.
    + rewrite app_Znth1 by lia.
      apply H12; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_5_3 : p038_decode_cyclic_entail_wit_5_3.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  entailer!.
  - intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength out_l_2) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      rewrite app_Znth1 by lia.
      apply H11; lia.
    + rewrite app_Znth1 by lia.
      apply H13; lia.
  - intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength out_l_2) with 0 by lia.
      simpl.
      rewrite Znth0_cons.
      rewrite app_Znth1 by lia.
      symmetry; exact H16.
    + rewrite app_Znth1 by lia.
      apply H12; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed. 

Lemma proof_of_p038_decode_cyclic_return_wit_1 : p038_decode_cyclic_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  assert (i = len) by lia.
  subst i.
  entailer!.
  - rewrite H15.
    rewrite CharArray.undef_seg_empty.
    entailer!.
  - assert (Hstrlen : forall xs : list Z,
        String.length (string_bridge.string_of_list xs) = List.length xs).
    {
      induction xs; simpl; auto.
    }
    assert (Hget : forall (xs : list Z) (n : nat),
        (n < List.length xs)%nat ->
        get_char (string_bridge.string_of_list xs) n =
        string_bridge.ascii_of (Znth (Z.of_nat n) xs 0)).
    {
      induction xs as [| x xs IH]; intros [| n] Hlt; simpl in Hlt; try lia.
      - unfold get_char; simpl.
        rewrite Znth0_cons.
        reflexivity.
      - change (get_char (string_bridge.string_of_list xs) n =
          string_bridge.ascii_of (Znth (Z.of_nat (S n)) (x :: xs) 0)).
        rewrite Znth_cons by lia.
        replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
        apply IH; lia.
    }
    assert (Hlen_l_nat : String.length (string_bridge.string_of_list l) = Z.to_nat len).
    {
      rewrite Hstrlen.
      apply Nat2Z.inj.
      rewrite <- Zlength_correct.
      rewrite H8.
      rewrite Z2Nat.id by lia.
      reflexivity.
    }
    assert (Hlen_out_nat : String.length (string_bridge.string_of_list out_l_2) = Z.to_nat len).
    {
      rewrite Hstrlen.
      apply Nat2Z.inj.
      rewrite <- Zlength_correct.
      rewrite H15.
      rewrite Z2Nat.id by lia.
      reflexivity.
    }
    assert (Hsrc_range : forall k,
        0 <= k < len -> 0 <= decode_source_index len k < len).
    {
      intros k Hk.
      unfold decode_source_index, full_decode_len.
      rewrite zdiv_equiv by lia.
      destruct (Z.ltb_spec0 k (len / 3 * 3)).
      - destruct (Z.eqb_spec (Z.rem (k + 1) 3) 1).
        + rewrite Z.rem_mod_nonneg in e by lia.
          pose proof (Z.div_mod (k + 1) 3 ltac:(lia)) as Hkp1div.
          rewrite e in Hkp1div.
          pose proof (Z.mod_pos_bound len 3 ltac:(lia)) as Hlenmod.
          pose proof (Z.div_mod len 3 ltac:(lia)) as Hlendiv.
          nia.
        + assert (k <> 0).
          {
            intro Hk0; subst k.
            apply n.
            change (Z.rem 1 3 = 1).
            apply Z.rem_small; lia.
          }
          lia.
      - lia.
    }
    assert (Hsrc : forall k,
        0 <= k < len ->
        Z.of_nat
          (decode_cyclic_source_index
            (String.length (string_bridge.string_of_list l)) (Z.to_nat k)) =
        decode_source_index len k).
    {
      intros k Hk.
      rewrite Hlen_l_nat.
      unfold decode_cyclic_source_index, decode_source_index, full_decode_len.
      rewrite zdiv_equiv by lia.
      assert (Hfullnat :
          Z.of_nat (Z.to_nat len / 3 * 3) = len / 3 * 3).
      {
        rewrite Nat2Z.inj_mul.
        rewrite Nat2Z.inj_div.
        rewrite Z2Nat.id by lia.
        reflexivity.
      }
      destruct (Z.ltb_spec0 k (len / 3 * 3)).
      - replace (Z.to_nat k <? Z.to_nat len / 3 * 3)%nat with true.
        2:{
          symmetry; apply Nat.ltb_lt.
          apply Nat2Z.inj_lt.
          rewrite Hfullnat, Z2Nat.id by lia.
          lia.
        }
        destruct (Z.eqb_spec (Z.rem (k + 1) 3) 1).
        + replace ((Z.to_nat k + 1) mod 3 =? 1)%nat with true.
          2:{
            symmetry; apply Nat.eqb_eq.
            apply Nat2Z.inj.
            rewrite Nat2Z.inj_mod.
            rewrite Nat2Z.inj_add.
            rewrite Z2Nat.id by lia.
            rewrite Z.rem_mod_nonneg in e by lia.
            exact e.
          }
          rewrite Nat2Z.inj_add.
          rewrite Z2Nat.id by lia.
          reflexivity.
        + replace ((Z.to_nat k + 1) mod 3 =? 1)%nat with false.
          2:{
            symmetry; apply Nat.eqb_neq.
            intro Hcontra.
            apply n.
            rewrite Z.rem_mod_nonneg by lia.
            apply (f_equal Z.of_nat) in Hcontra.
            change (Z.of_nat ((Z.to_nat k + 1) mod 3) = 1) in Hcontra.
            rewrite Nat2Z.inj_mod in Hcontra.
            rewrite Nat2Z.inj_add in Hcontra.
            rewrite Z2Nat.id in Hcontra by lia.
            exact Hcontra.
          }
          assert (0 < k).
          {
            destruct (Z.eq_dec k 0); [|lia].
            subst k.
            exfalso; apply n.
            reflexivity.
          }
          rewrite Nat2Z.inj_sub by lia.
          rewrite Z2Nat.id by lia.
          reflexivity.
      - replace (Z.to_nat k <? Z.to_nat len / 3 * 3)%nat with false.
        2:{
          symmetry; apply Nat.ltb_ge.
          apply Nat2Z.inj_le.
          rewrite Hfullnat, Z2Nat.id by lia.
          lia.
        }
        rewrite Z2Nat.id by lia.
        reflexivity.
    }
    unfold problem_38_spec.
    split.
    + rewrite Hlen_l_nat, Hlen_out_nat.
      reflexivity.
    + intros n Hn.
      rewrite Hget.
      2:{
        rewrite <- Hstrlen.
        rewrite Hlen_out_nat.
        rewrite <- Hlen_l_nat.
        exact Hn.
      }
      rewrite Hget.
      2:{
        rewrite <- Hstrlen.
        apply Nat2Z.inj_lt.
        rewrite Hlen_l_nat.
        rewrite Z2Nat.id by lia.
        replace n with (Z.to_nat (Z.of_nat n)) by lia.
        replace
          (Z.of_nat
            (decode_cyclic_source_index (Z.to_nat len)
              (Z.to_nat (Z.of_nat n))))
        with (decode_source_index len (Z.of_nat n)).
        apply Hsrc_range.
        split; [lia|].
        rewrite <- (Z2Nat.id len) by lia.
        apply Nat2Z.inj_lt.
        rewrite <- Hlen_l_nat.
        exact Hn.
        rewrite <- Hlen_l_nat.
        rewrite Hsrc; [reflexivity|].
        split; [lia|].
        rewrite <- (Z2Nat.id len) by lia.
        apply Nat2Z.inj_lt.
        rewrite <- Hlen_l_nat.
        replace (Z.to_nat (Z.of_nat n)) with n by lia.
        exact Hn.
      }
      rewrite H13.
      2:{
        split; [lia|].
        rewrite H15.
        rewrite <- (Z2Nat.id len) by lia.
        apply Nat2Z.inj_lt.
        rewrite <- Hlen_l_nat.
        replace (Z.to_nat (Z.of_nat n)) with n by lia.
        exact Hn.
      }
      unfold decode_char.
      replace n with (Z.to_nat (Z.of_nat n)) by lia.
      rewrite <- Hsrc.
      2:{
        split; [lia|].
        rewrite <- (Z2Nat.id len) by lia.
        apply Nat2Z.inj_lt.
        rewrite <- Hlen_l_nat.
        replace (Z.to_nat (Z.of_nat n)) with n by lia.
        exact Hn.
      }
      replace (Z.to_nat (Z.of_nat (Z.to_nat (Z.of_nat n))))
        with (Z.to_nat (Z.of_nat n)) by lia.
      reflexivity.
  - intros k Hk.
    apply H14; lia.
Qed. 
