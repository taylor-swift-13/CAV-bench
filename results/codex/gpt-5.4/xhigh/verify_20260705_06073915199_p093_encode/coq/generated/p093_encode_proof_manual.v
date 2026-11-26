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
From SimpleC.EE.CAV.verify_20260705_06073915199_p093_encode Require Import p093_encode_goal.
Require Import string_bridge.
Require Import p093_encode.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (((&( "n"))) # Int |-> len).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_seg retval 0 (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption | dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 - 32) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        rewrite app_Znth1 by lia.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 122) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        repeat match goal with
        | |- context [Z.eqb ?x ?y] =>
            let Heq := fresh "Heq" in
            destruct (Z.eqb x y) eqn:Heq;
            [apply Z.eqb_eq in Heq; lia | simpl in *]
        end.
        destruct (Z.eqb (Znth i l 0 - 32) 65) eqn:Heq65;
          [apply Z.eqb_eq in Heq65; exfalso; apply H9; exact Heq65 | simpl in *].
        destruct (Z.eqb (Znth i l 0 - 32) 69) eqn:Heq69;
          [apply Z.eqb_eq in Heq69; exfalso; apply H8; exact Heq69 | simpl in *].
        destruct (Z.eqb (Znth i l 0 - 32) 73) eqn:Heq73;
          [apply Z.eqb_eq in Heq73; exfalso; apply H7; exact Heq73 | simpl in *].
        destruct (Z.eqb (Znth i l 0 - 32) 79) eqn:Heq79;
          [apply Z.eqb_eq in Heq79; exfalso; apply H6; exact Heq79 | simpl in *].
        destruct (Z.eqb (Znth i l 0 - 32) 85) eqn:Heq85;
          [apply Z.eqb_eq in Heq85; exfalso; apply H5; exact Heq85 | simpl in *].
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        rewrite app_Znth1 by lia.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 + 32) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 90) eqn:Hleb3;
          [apply Z.leb_le in Hleb3 | apply Z.leb_gt in Hleb3];
          simpl in *; try lia.
        repeat match goal with
        | |- context [Z.eqb ?x ?y] =>
            let Heq := fresh "Heq" in
            destruct (Z.eqb x y) eqn:Heq;
            [ apply Z.eqb_eq in Heq;
              match goal with
              | Hneq : x <> y |- _ => exfalso; apply Hneq; exact Heq
              | Hneq : y <> x |- _ => exfalso; apply Hneq; symmetry; exact Heq
              end
            | simpl in *]
        end.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        rewrite app_Znth1 by lia.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        repeat match goal with
        | |- context [Z.eqb ?x ?y] =>
            let Heq := fresh "Heq" in
            destruct (Z.eqb x y) eqn:Heq;
            [apply Z.eqb_eq in Heq; lia | simpl in *]
        end.
        assert (Hrange : 0 <= Znth i l 0 < 256).
        {
          match goal with
          | Hascii : ascii_range l |- _ =>
              unfold ascii_range in Hascii;
              apply Hascii; lia
          end.
        }
        rewrite signed_last_nbits_eq by lia.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        rewrite app_Znth1 by lia.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        end.
        assert (Hrange : 0 <= Znth i l 0 < 256).
        {
          match goal with
          | Hascii : ascii_range l |- _ =>
              unfold ascii_range in Hascii;
              apply Hascii; lia
          end.
        }
        rewrite signed_last_nbits_eq by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < len -> Znth kk l 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Proof.
  pre_process.
  exfalso.
  match goal with
  | Hpre : problem_93_pre l,
    Hlen : Zlength l = len,
    H0 : 0 <= i,
    Hlt : i < len,
    Hgt : Znth i (l ++ 0 :: nil) 0 > 122 |- _ =>
      assert (Hrange : 0 <= i < Zlength l) by lia;
      specialize (Hpre i Hrange);
      rewrite app_Znth1 in Hgt by (rewrite Hlen; lia);
      destruct Hpre as [Hupper | [Hlower | Hspace]];
      unfold is_upper, is_lower, is_space in *;
      lia
  end.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Proof.
  pre_process.
  exfalso.
  match goal with
  | Hpre : problem_93_pre l,
    Hlen : Zlength l = len,
    H0 : 0 <= i,
    Hlt : i < len,
    Hgt : Znth i (l ++ 0 :: nil) 0 > 90,
    Hlt97 : Znth i (l ++ 0 :: nil) 0 < 97 |- _ =>
      assert (Hrange : 0 <= i < Zlength l) by lia;
      specialize (Hpre i Hrange);
      rewrite app_Znth1 in Hgt by (rewrite Hlen; lia);
      rewrite app_Znth1 in Hlt97 by (rewrite Hlen; lia);
      destruct Hpre as [Hupper | [Hlower | Hspace]];
      unfold is_upper, is_lower, is_space in *;
      lia
  end.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 + 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 90) eqn:Hleb3;
          [apply Z.leb_le in Hleb3 | apply Z.leb_gt in Hleb3];
          simpl in *; try lia.
        replace (Znth i l 0 + 32) with 111 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 + 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 90) eqn:Hleb3;
          [apply Z.leb_le in Hleb3 | apply Z.leb_gt in Hleb3];
          simpl in *; try lia.
        replace (Znth i l 0 + 32) with 101 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 - 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 122) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        replace (Znth i l 0 - 32) with 85 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 - 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 122) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        replace (Znth i l 0 - 32) with 73 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 - 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 122) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        replace (Znth i l 0 - 32) with 65 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 - 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 122) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        replace (Znth i l 0 - 32) with 69 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 - 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 122) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        replace (Znth i l 0 - 32) with 79 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 + 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 90) eqn:Hleb3;
          [apply Z.leb_le in Hleb3 | apply Z.leb_gt in Hleb3];
          simpl in *; try lia.
        replace (Znth i l 0 + 32) with 97 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 + 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 90) eqn:Hleb3;
          [apply Z.leb_le in Hleb3 | apply Z.leb_gt in Hleb3];
          simpl in *; try lia.
        replace (Znth i l 0 + 32) with 105 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 + 32 + 2) :: nil).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    all: try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprefix : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 = encode_char (Znth kk l 0) |- _ =>
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        unfold encode_char, swap_case, is_vowel.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hleb1;
          [apply Z.leb_le in Hleb1 | apply Z.leb_gt in Hleb1];
          simpl in *; try lia.
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hleb2;
          [apply Z.leb_le in Hleb2 | apply Z.leb_gt in Hleb2];
          simpl in *; try lia.
        destruct (Z.leb (Znth i l 0) 90) eqn:Hleb3;
          [apply Z.leb_le in Hleb3 | apply Z.leb_gt in Hleb3];
          simpl in *; try lia.
        replace (Znth i l 0 + 32) with 117 by lia.
        vm_compute.
        reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall kk : Z,
            0 <= kk /\ kk < i -> Znth kk out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        rewrite Z.sub_diag.
        simpl.
        rewrite Znth0_cons.
        repeat match goal with
        | Htmp : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
            rewrite app_Znth1 in Htmp by lia
        | |- context [Znth i (l ++ 0 :: nil) 0] =>
            rewrite app_Znth1 by lia
        end.
        lia.
Qed.

Lemma proof_of_p093_encode_return_wit_1 : p093_encode_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  match goal with
  | Hlen : Zlength out_prefix = len |- _ => rewrite Hlen
  end.
  Exists out_prefix.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_prefix (cons 0 nil))).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      intros k Hk.
      rewrite <- Hi in Hk.
      apply H11; exact Hk.
    + dump_pre_spatial.
      unfold problem_93_spec.
      split.
      * rewrite H3. exact Hi.
      * intros k Hk.
        rewrite H3 in Hk.
        rewrite <- Hi in Hk.
        apply H10; exact Hk.
Qed.
