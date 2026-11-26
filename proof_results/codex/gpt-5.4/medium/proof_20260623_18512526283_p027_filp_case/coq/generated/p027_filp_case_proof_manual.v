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
From SimpleC.EE.CAV.proof_20260623_18512526283_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Load "examples/CAV/proof_20260623_18512526283_p027_filp_case/deps/string_bridge".
Require Import p027_filp_case.
Local Open Scope sac.

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  sep_apply CharArray.undef_full_to_undef_seg.
  Exists (@nil Z).
  subst retval_2.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel ((&( "n" )) # Int |-> len).
    cancel (CharArray.undef_seg retval 0 (len + 1)).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H11.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (Zlength out_l_2) with i by lia.
        rewrite Z.sub_diag.
        simpl.
        rewrite app_Znth1 by lia.
        rewrite app_Znth1 in H0, H1, H2 by lia.
        rewrite Znth0_cons.
        unfold flip_char.
        replace (Z.leb 97 (Znth i l 0)) with false by (destruct (Z.leb_spec0 97 (Znth i l 0)); lia).
        simpl.
        replace (Z.leb 65 (Znth i l 0)) with true by (destruct (Z.leb_spec0 65 (Znth i l 0)); lia).
        replace (Z.leb (Znth i l 0) 90) with false by (destruct (Z.leb_spec0 (Znth i l 0) 90); lia).
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_2 : p027_filp_case_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hrange_i: 0 <= Znth i l 0 <= 127).
  { apply H7. lia. }
  assert (Hcast: signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 =
                 Znth i (app l (cons 0 nil)) 0).
  {
    rewrite app_Znth1 by lia.
    rewrite signed_last_nbits_eq; lia.
  }
  rewrite Hcast.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H12.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (Zlength out_l_2) with i by lia.
        rewrite Z.sub_diag.
        simpl.
        rewrite app_Znth1 by lia.
        rewrite app_Znth1 in H0, H1, H2, H3 by lia.
        rewrite Znth0_cons.
        unfold flip_char.
        replace (Z.leb 97 (Znth i l 0)) with true by (destruct (Z.leb_spec0 97 (Znth i l 0)); lia).
        replace (Z.leb (Znth i l 0) 122) with false by (destruct (Z.leb_spec0 (Znth i l 0) 122); lia).
        simpl.
        replace (Z.leb 65 (Znth i l 0)) with true by (destruct (Z.leb_spec0 65 (Znth i l 0)); lia).
        replace (Z.leb (Znth i l 0) 90) with false by (destruct (Z.leb_spec0 (Znth i l 0) 90); lia).
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_3 : p027_filp_case_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hrange_i: 0 <= Znth i l 0 <= 127).
  { apply H5. lia. }
  assert (Hcast: signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 =
                 Znth i (app l (cons 0 nil)) 0).
  {
    rewrite app_Znth1 by lia.
    rewrite signed_last_nbits_eq; lia.
  }
  rewrite Hcast.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H10.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (Zlength out_l_2) with i by lia.
        rewrite Z.sub_diag.
        simpl.
        rewrite app_Znth1 by lia.
        rewrite app_Znth1 in H0, H1 by lia.
        rewrite Znth0_cons.
        unfold flip_char.
        replace (Z.leb 97 (Znth i l 0)) with false by (destruct (Z.leb_spec0 97 (Znth i l 0)); lia).
        simpl.
        replace (Z.leb 65 (Znth i l 0)) with false by (destruct (Z.leb_spec0 65 (Znth i l 0)); lia).
        simpl.
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_4 : p027_filp_case_entail_wit_2_4.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 + 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H11.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (Zlength out_l_2) with i by lia.
        rewrite Z.sub_diag.
        simpl.
        rewrite app_Znth1 by lia.
        rewrite app_Znth1 in H0, H1, H2 by lia.
        rewrite Znth0_cons.
        unfold flip_char.
        replace (Z.leb 97 (Znth i l 0)) with false by (destruct (Z.leb_spec0 97 (Znth i l 0)); lia).
        simpl.
        replace (Z.leb 65 (Znth i l 0)) with true by (destruct (Z.leb_spec0 65 (Znth i l 0)); lia).
        replace (Z.leb (Znth i l 0) 90) with true by (destruct (Z.leb_spec0 (Znth i l 0) 90); lia).
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_5 : p027_filp_case_entail_wit_2_5.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 - 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial; auto; lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H10.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (Zlength out_l_2) with i by lia.
        rewrite Z.sub_diag.
        simpl.
        rewrite app_Znth1 by lia.
        rewrite app_Znth1 in H0, H1 by lia.
        rewrite Znth0_cons.
        unfold flip_char.
        replace (Z.leb 97 (Znth i l 0)) with true by (destruct (Z.leb_spec0 97 (Znth i l 0)); lia).
        replace (Z.leb (Znth i l 0) 122) with true by (destruct (Z.leb_spec0 (Znth i l 0) 122); lia).
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_return_wit_1 : p027_filp_case_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  sepcon_assoc_change.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    replace (len + 1) with (Zlength out_l_2 + 1) by lia.
    cancel (CharArray.full out (Zlength out_l_2 + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      intros k Hk.
      pose proof (H8 k) as Hflip.
      assert (Hk_out : 0 <= k < Zlength out_l_2) by lia.
      specialize (Hflip Hk_out).
      rewrite Hflip.
      unfold flip_char.
      destruct (andb (Z.leb 97 (Znth k l 0)) (Z.leb (Znth k l 0) 122)) eqn:Hlower.
      * apply andb_true_iff in Hlower as [Hlower1 Hlower2].
        apply Z.leb_le in Hlower1.
        apply Z.leb_le in Hlower2.
        lia.
      * destruct (andb (Z.leb 65 (Znth k l 0)) (Z.leb (Znth k l 0) 90)) eqn:Hupper.
        -- apply andb_true_iff in Hupper as [Hupper1 Hupper2].
           apply Z.leb_le in Hupper1.
           apply Z.leb_le in Hupper2.
           lia.
        -- apply H4. exact Hk.
    + dump_pre_spatial. exact Hi.
    + dump_pre_spatial.
      assert (Hlen_l_nat : String.length (string_bridge.string_of_list l) = Z.to_nat len).
      {
        assert (Hstring_len : forall xs, (String.length (string_bridge.string_of_list xs) = List.length xs)%nat).
        { intros xs; induction xs; simpl; [reflexivity | rewrite IHxs; reflexivity]. }
        rewrite Hstring_len.
        rewrite Zlength_correct in H1.
        apply (f_equal Z.to_nat) in H1.
        rewrite Nat2Z.id in H1.
        exact H1.
      }
      assert (Hlen_out_nat : String.length (string_bridge.string_of_list out_l_2) = Z.to_nat len).
      {
        assert (Hstring_len_out : forall xs, (String.length (string_bridge.string_of_list xs) = List.length xs)%nat).
        { intros xs; induction xs; simpl; [reflexivity | rewrite IHxs; reflexivity]. }
        rewrite Hstring_len_out.
        rewrite Zlength_correct in Hi.
        apply (f_equal Z.to_nat) in Hi.
        rewrite Nat2Z.id in Hi.
        exact Hi.
      }
      assert (Hget_string :
        forall xs n,
          (n < String.length (string_bridge.string_of_list xs))%nat ->
          String.get n (string_bridge.string_of_list xs) = Some (string_bridge.ascii_of (Znth (Z.of_nat n) xs 0))).
      {
        intros xs.
        induction xs as [|x xs IH]; intros [|n] Hn; simpl in *.
        - lia.
        - exfalso; lia.
        - reflexivity.
        - rewrite Znth_cons by lia.
          replace (Z.pos (Pos.of_succ_nat n) - 1) with (Z.of_nat n) by lia.
          apply IH. lia.
      }
      assert (Hascii_nat : forall z, 0 <= z <= 127 -> nat_of_ascii (string_bridge.ascii_of z) = Z.to_nat z).
      {
        intros z Hz.
        unfold string_bridge.ascii_of.
        rewrite nat_ascii_embedding; lia.
      }
      unfold problem_27_spec.
      split.
      * replace (String.length (string_bridge.string_of_list l)) with (Z.to_nat len) by (symmetry; exact Hlen_l_nat).
        replace (String.length (string_bridge.string_of_list out_l_2)) with (Z.to_nat len) by (symmetry; exact Hlen_out_nat).
        reflexivity.
      * intros idx c Hidx Hget.
        assert (Hin_range : 0 <= Z.of_nat idx < len).
        {
          split.
          - lia.
          - apply Nat2Z.inj_lt in Hidx. lia.
        }
        assert (Hin_range_l : 0 <= Z.of_nat idx < Zlength l).
        { rewrite H1. exact Hin_range. }
        pose proof (H3 (Z.of_nat idx) Hin_range_l) as Hz_range.
        pose proof (H8 (Z.of_nat idx)) as Hflip_idx.
        assert (Hidx_out : 0 <= Z.of_nat idx < Zlength out_l_2) by lia.
        specialize (Hflip_idx Hidx_out).
        assert (Hc_eq : c = string_bridge.ascii_of (Znth (Z.of_nat idx) l 0)).
        {
          rewrite Hget_string in Hget by exact Hidx.
          inversion Hget. reflexivity.
        }
        subst c.
        assert (Hout_get :
          String.get idx (string_bridge.string_of_list out_l_2) =
          Some (string_bridge.ascii_of (flip_char (Znth (Z.of_nat idx) l 0)))).
        {
          assert (Hidx_out_nat : (idx < String.length (string_bridge.string_of_list out_l_2))%nat).
          { rewrite Hlen_out_nat. rewrite Hlen_l_nat in Hidx. exact Hidx. }
          rewrite Hget_string by exact Hidx_out_nat.
          now rewrite Hflip_idx.
        }
        split.
        -- intros Hlow.
           unfold IsLow in Hlow.
           rewrite Hascii_nat in Hlow by exact Hz_range.
           destruct Hlow as [Hlow_nat1 Hlow_nat2].
           assert (Hlow1 : 97 <= Znth (Z.of_nat idx) l 0).
           {
             apply Nat2Z.inj_le in Hlow_nat1.
             change (97 <= Z.of_nat (Z.to_nat (Znth (Z.of_nat idx) l 0))) in Hlow_nat1.
             rewrite Z2Nat.id in Hlow_nat1 by lia.
             exact Hlow_nat1.
           }
           assert (Hlow2 : Znth (Z.of_nat idx) l 0 <= 122).
           {
             apply Nat2Z.inj_le in Hlow_nat2.
             change (Z.of_nat (Z.to_nat (Znth (Z.of_nat idx) l 0)) <= 122) in Hlow_nat2.
             rewrite Z2Nat.id in Hlow_nat2 by lia.
             exact Hlow_nat2.
           }
           assert (Hzlow : 97 <= Znth (Z.of_nat idx) l 0 <= 122) by lia.
           assert (Hupper_char :
             Upper (string_bridge.ascii_of (Znth (Z.of_nat idx) l 0)) =
             string_bridge.ascii_of (Znth (Z.of_nat idx) l 0 - 32)).
           {
             unfold Upper.
             rewrite Hascii_nat by exact Hz_range.
             assert (Hguard :
               ((nat_of_ascii "a" <=? Z.to_nat (Znth (Z.of_nat idx) l 0%Z))%nat &&
                (Z.to_nat (Znth (Z.of_nat idx) l 0%Z) <=? nat_of_ascii "z")%nat)%bool = true).
             {
               apply andb_true_iff.
               split; apply Nat.leb_le; assumption.
             }
             rewrite Hguard.
             simpl.
             unfold string_bridge.ascii_of.
             f_equal.
             rewrite Z2Nat.inj_sub by lia.
             reflexivity.
           }
           rewrite Hupper_char.
           unfold flip_char in Hout_get.
           replace (Z.leb 97 (Znth (Z.of_nat idx) l 0)) with true in Hout_get by (destruct (Z.leb_spec0 97 (Znth (Z.of_nat idx) l 0)); lia).
           replace (Z.leb (Znth (Z.of_nat idx) l 0) 122) with true in Hout_get by (destruct (Z.leb_spec0 (Znth (Z.of_nat idx) l 0) 122); lia).
           simpl in Hout_get.
           exact Hout_get.
        -- split.
           ++ intros Hup.
              unfold IsUp in Hup.
              rewrite Hascii_nat in Hup by exact Hz_range.
              destruct Hup as [Hup_nat1 Hup_nat2].
              assert (Hup1 : 65 <= Znth (Z.of_nat idx) l 0).
              {
                apply Nat2Z.inj_le in Hup_nat1.
                change (65 <= Z.of_nat (Z.to_nat (Znth (Z.of_nat idx) l 0))) in Hup_nat1.
                rewrite Z2Nat.id in Hup_nat1 by lia.
                exact Hup_nat1.
              }
              assert (Hup2 : Znth (Z.of_nat idx) l 0 <= 90).
              {
                apply Nat2Z.inj_le in Hup_nat2.
                change (Z.of_nat (Z.to_nat (Znth (Z.of_nat idx) l 0)) <= 90) in Hup_nat2.
                rewrite Z2Nat.id in Hup_nat2 by lia.
                exact Hup_nat2.
              }
              assert (Hlower_char :
                Lower (string_bridge.ascii_of (Znth (Z.of_nat idx) l 0)) =
                string_bridge.ascii_of (Znth (Z.of_nat idx) l 0 + 32)).
              {
                unfold Lower.
                rewrite Hascii_nat by exact Hz_range.
                assert (Hguard :
                  ((nat_of_ascii "A" <=? Z.to_nat (Znth (Z.of_nat idx) l 0%Z))%nat &&
                   (Z.to_nat (Znth (Z.of_nat idx) l 0%Z) <=? nat_of_ascii "Z")%nat)%bool = true).
                {
                  apply andb_true_iff.
                  split; apply Nat.leb_le; assumption.
                }
                rewrite Hguard.
                simpl.
                unfold string_bridge.ascii_of.
                f_equal.
                lia.
              }
              rewrite Hlower_char.
              unfold flip_char in Hout_get.
              replace (Z.leb 97 (Znth (Z.of_nat idx) l 0)) with false in Hout_get by (destruct (Z.leb_spec0 97 (Znth (Z.of_nat idx) l 0)); lia).
              replace (Z.leb 65 (Znth (Z.of_nat idx) l 0)) with true in Hout_get by (destruct (Z.leb_spec0 65 (Znth (Z.of_nat idx) l 0)); lia).
              replace (Z.leb (Znth (Z.of_nat idx) l 0) 90) with true in Hout_get by (destruct (Z.leb_spec0 (Znth (Z.of_nat idx) l 0) 90); lia).
              simpl in Hout_get.
              exact Hout_get.
           ++ intros Hnone.
              unfold flip_char in Hout_get.
              destruct (andb (Z.leb 97 (Znth (Z.of_nat idx) l 0)) (Z.leb (Znth (Z.of_nat idx) l 0) 122)) eqn:Hlower.
              ** apply andb_true_iff in Hlower as [Hlower1 Hlower2].
                 apply Z.leb_le in Hlower1.
                 apply Z.leb_le in Hlower2.
                 exfalso.
                 apply (proj1 Hnone).
                 unfold IsLow.
                 rewrite Hascii_nat by exact Hz_range.
                 split.
                 { replace 97%nat with (Z.to_nat 97) by reflexivity.
                   apply Nat2Z.inj_le.
                   change (97 <= Z.of_nat (Z.to_nat (Znth (Z.of_nat idx) l 0))).
                   rewrite Z2Nat.id by lia.
                   lia. }
                 { replace 122%nat with (Z.to_nat 122) by reflexivity.
                   apply Nat2Z.inj_le.
                   change (Z.of_nat (Z.to_nat (Znth (Z.of_nat idx) l 0)) <= 122).
                   rewrite Z2Nat.id by lia.
                   lia. }
              ** destruct (andb (Z.leb 65 (Znth (Z.of_nat idx) l 0)) (Z.leb (Znth (Z.of_nat idx) l 0) 90)) eqn:Hupper.
                 --- apply andb_true_iff in Hupper as [Hupper1 Hupper2].
                     apply Z.leb_le in Hupper1.
                     apply Z.leb_le in Hupper2.
                     exfalso.
                     apply (proj2 Hnone).
                      unfold IsUp.
                      rewrite Hascii_nat by exact Hz_range.
                      split.
                      { replace 65%nat with (Z.to_nat 65) by reflexivity.
                        apply Nat2Z.inj_le.
                        change (65 <= Z.of_nat (Z.to_nat (Znth (Z.of_nat idx) l 0))).
                        rewrite Z2Nat.id by lia.
                        lia. }
                      { replace 90%nat with (Z.to_nat 90) by reflexivity.
                        apply Nat2Z.inj_le.
                        change (Z.of_nat (Z.to_nat (Znth (Z.of_nat idx) l 0)) <= 90).
                        rewrite Z2Nat.id by lia.
                        lia. }
                 --- exact Hout_get.
Qed.
