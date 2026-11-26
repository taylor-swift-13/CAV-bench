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
From SimpleC.EE.CAV.verify_20260619_15230611839_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p027_filp_case.
Local Open Scope sac.

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
    rewrite CharArray.seg_empty.
    cancel.
    entailer!.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity;
      intros; lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite app_Znth1 in * by lia.
      unfold flip_char.
      destruct (Z.leb_spec 97 (Znth i l 0)); try lia.
      destruct (Z.leb_spec (Znth i l 0) 122); try lia.
      reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_2 : p027_filp_case_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite app_Znth1 in * by lia.
      unfold flip_char.
      destruct (Z.leb_spec 97 (Znth i l 0)); try lia.
      destruct (Z.leb_spec 65 (Znth i l 0)); try lia.
      destruct (Z.leb_spec (Znth i l 0) 90); try lia.
      reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_3 : p027_filp_case_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite app_Znth1 in * by lia.
      unfold flip_char.
      destruct (Z.leb_spec 97 (Znth i l 0)); try lia.
      destruct (Z.leb_spec 65 (Znth i l 0)); try lia.
      reflexivity.
    + rewrite app_Znth1 in * by lia.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
    + rewrite app_Znth1 in * by lia.
      match goal with
      | Hcr : char_range l |- _ =>
          unfold char_range in Hcr; specialize (Hcr i); lia
      end.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_4 : p027_filp_case_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite app_Znth1 in * by lia.
      unfold flip_char.
      destruct (Z.leb_spec 97 (Znth i l 0)); try lia.
      destruct (Z.leb_spec (Znth i l 0) 122); try lia.
      destruct (Z.leb_spec 65 (Znth i l 0)); try lia.
      destruct (Z.leb_spec (Znth i l 0) 90); try lia.
      reflexivity.
    + rewrite app_Znth1 in * by lia.
      match goal with
      | Hcr : char_range l |- _ =>
          unfold char_range in Hcr; specialize (Hcr i); lia
      end.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_5 : p027_filp_case_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite app_Znth1 in * by lia.
      unfold flip_char.
      destruct (Z.leb_spec 97 (Znth i l 0)); try lia.
      destruct (Z.leb_spec 65 (Znth i l 0)); try lia.
      destruct (Z.leb_spec (Znth i l 0) 90); try lia.
      reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_3 : p027_filp_case_entail_wit_3.
Proof.
  pre_process.
  Exists (out_l_2 ++ w :: nil).
  split_pure_spatial.
  - cancel.
    cancel (CharArray.seg out 0 (i + 1) (out_l_2 ++ w :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + intros k Hk.
      assert (k < i \/ k = i) as [Hlt | Heq] by lia.
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 = flip_char (Znth k l 0) |- _ =>
            apply Hprev; lia
        end.
      * subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth0_cons.
        assumption.
    + intros k Hk.
      assert (k < i \/ k = i) as [Hlt | Heq] by lia.
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k out_l_2 0 <> 0 |- _ =>
            apply Hprev; lia
        end.
      * subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth0_cons.
        assumption.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_4 : p027_filp_case_entail_wit_4.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  split_pure_spatial.
  - rewrite CharArray.undef_seg_empty.
    replace (Zlength out_l) with len by lia.
    cancel.
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    entailer!.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + intros k Hk.
      match goal with
      | H : forall k : Z, 0 <= k < Zlength out_l -> _ |- _ =>
          rewrite H by lia; reflexivity
      end.
    + intros k Hk.
      match goal with
      | H : forall k : Z, 0 <= k < Zlength out_l -> Znth k out_l 0 <> 0 |- _ =>
          apply H; lia
      end.
    + assert (Hstrlen : forall xs : list Z,
                Z.of_nat (String.length (string_of_list xs)) = Zlength xs).
      { induction xs as [|x xs IH]; simpl.
        - reflexivity.
        - rewrite Zlength_cons, <- IH. lia. }
      assert (Hget : forall (xs : list Z) (n : nat),
                (n < String.length (string_of_list xs))%nat ->
                String.get n (string_of_list xs) =
                Some (ascii_of (Znth (Z.of_nat n) xs 0))).
      { induction xs as [|x xs IH]; intros [|n] Hn; simpl in *; try lia.
        - reflexivity.
        - rewrite Znth_cons by lia.
          replace (Z.pos (Pos.of_succ_nat n) - 1) with (Z.of_nat n) by lia.
          apply IH. lia. }
      assert (Hascii : forall z : Z,
                0 <= z <= 127 ->
                nat_of_ascii (ascii_of z) = Z.to_nat z).
      { intros z Hz.
        unfold ascii_of.
        rewrite nat_ascii_embedding; lia. }
      assert (Hlow_iff : forall z : Z,
                0 <= z <= 127 ->
                IsLow (ascii_of z) <-> 97 <= z <= 122).
      { intros z Hz.
        unfold IsLow.
        rewrite Hascii by lia.
        change (nat_of_ascii "a") with 97%nat.
        change (nat_of_ascii "z") with 122%nat.
        lia. }
      assert (Hup_iff : forall z : Z,
                0 <= z <= 127 ->
                IsUp (ascii_of z) <-> 65 <= z <= 90).
      { intros z Hz.
        unfold IsUp.
        rewrite Hascii by lia.
        change (nat_of_ascii "A") with 65%nat.
        change (nat_of_ascii "Z") with 90%nat.
        lia. }
      assert (Hupper : forall z : Z,
                0 <= z <= 127 ->
                IsLow (ascii_of z) ->
                ascii_of (flip_char z) = Upper (ascii_of z)).
      { intros z Hz Hlow.
        pose proof (proj1 (Hlow_iff z Hz) Hlow) as Hzlow.
        unfold flip_char, Upper.
        destruct (Z.leb_spec 97 z); try lia.
        destruct (Z.leb_spec z 122); try lia.
        rewrite Hascii by lia.
        change (nat_of_ascii "a") with 97%nat.
        change (nat_of_ascii "z") with 122%nat.
        replace (97 <=? Z.to_nat z)%nat with true by (symmetry; apply Nat.leb_le; lia).
        replace (Z.to_nat z <=? 122)%nat with true by (symmetry; apply Nat.leb_le; lia).
        simpl.
        unfold ascii_of.
        f_equal.
        lia. }
      assert (Hlower : forall z : Z,
                0 <= z <= 127 ->
                IsUp (ascii_of z) ->
                ascii_of (flip_char z) = Lower (ascii_of z)).
      { intros z Hz Hup.
        pose proof (proj1 (Hup_iff z Hz) Hup) as Hzup.
        unfold flip_char, Lower.
        destruct (Z.leb_spec 97 z); destruct (Z.leb_spec z 122);
          try (exfalso; lia);
          destruct (Z.leb_spec 65 z); try lia;
          destruct (Z.leb_spec z 90); try lia;
          rewrite Hascii by lia;
          change (nat_of_ascii "A") with 65%nat;
          change (nat_of_ascii "Z") with 90%nat;
          replace (65 <=? Z.to_nat z)%nat with true by (symmetry; apply Nat.leb_le; lia);
          replace (Z.to_nat z <=? 90)%nat with true by (symmetry; apply Nat.leb_le; lia);
          simpl;
          unfold ascii_of;
          f_equal;
          lia. }
      assert (Hsame : forall z : Z,
                0 <= z <= 127 ->
                ~ IsLow (ascii_of z) /\ ~ IsUp (ascii_of z) ->
                ascii_of (flip_char z) = ascii_of z).
      { intros z Hz [Hnlow Hnup].
        unfold flip_char.
        destruct (Z.leb_spec 97 z);
          destruct (Z.leb_spec z 122);
          try (exfalso; apply Hnlow; apply Hlow_iff; lia);
          destruct (Z.leb_spec 65 z);
          destruct (Z.leb_spec z 90);
          try (exfalso; apply Hnup; apply Hup_iff; lia);
          reflexivity. }
      unfold problem_27_spec.
      split.
      * apply Nat2Z.inj.
        rewrite !Hstrlen.
        lia.
      * intros n c Hn Hgetc.
        pose proof (Hget l n Hn) as Hgetc'.
        rewrite Hgetc' in Hgetc.
        inversion Hgetc; subst c; clear Hgetc.
        assert (Hk : 0 <= Z.of_nat n < len).
        { rewrite <- H5, <- Hstrlen. lia. }
        assert (Hz : 0 <= Znth (Z.of_nat n) l 0 <= 127).
        { match goal with
          | H : char_range l |- _ =>
              unfold char_range in H; apply H; lia
          end. }
        assert (Houtn : (n < String.length (string_of_list out_l))%nat).
        { apply Nat2Z.inj_lt.
          rewrite !Hstrlen.
          lia. }
        rewrite (Hget out_l n Houtn).
        match goal with
        | H : forall k : Z, 0 <= k < Zlength out_l ->
              Znth k out_l 0 = flip_char (Znth k l 0) |- _ =>
            rewrite H by lia
        end.
        split.
        -- intro Hlow.
           rewrite Hupper by assumption.
           reflexivity.
        -- split.
           ++ intro Hup.
              rewrite Hlower by assumption.
              reflexivity.
           ++ intro Hnone.
              rewrite Hsame by assumption.
              reflexivity.
Qed.

Lemma proof_of_p027_filp_case_return_wit_1 : p027_filp_case_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.seg_to_full out 0 (Zlength out_l_2 + 1) (out_l_2 ++ 0 :: nil)).
    replace (out + 0 * sizeof(CHAR)) with out by lia.
    replace (Zlength out_l_2 + 1 - 0) with (len + 1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.
