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
From SimpleC.EE.CAV.verify_20260618_2249497247_p161_solve Require Import p161_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p161_solve.
Local Open Scope sac.

Lemma proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  unfold contains_letter_prefix, contains_letter_list.
  simpl.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full retval (len + 1)).
    cancel (((&( "n"))) # Int |-> len).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Proof. Admitted. 

Lemma proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg out (len + 1)).
  rewrite (CharArray.full_empty out 0).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - entailer!.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_1 : p161_solve_entail_wit_4_1.
Proof.
  pre_process.
  replace (Znth i (app l (cons 0 nil)) 0) with (Znth i l 0) in * by (rewrite app_Znth1; lia).
  Exists (out_prefix_2 ++ signed_last_nbits (Znth i l 0) 8 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (out_prefix_2 ++ signed_last_nbits (Znth i l 0) 8 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - entailer!.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hpref : forall t : Z, 0 <= t < i -> Znth t out_prefix_2 0 = flip_char (Znth t l 0) |- _ =>
            apply Hpref; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        unfold flip_char, is_lower_zb, is_upper_zb.
        assert (Hrange : 0 <= Znth i l 0 <= 127).
        {
          match goal with
          | Har : ascii_range l |- _ => apply Har; lia
          end.
        }
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hlo.
        2: {
          apply Z.leb_nle in Hlo.
          assert (97 <= Znth i l 0) by lia.
          contradiction.
        }
        destruct (Z.leb (Znth i l 0) 122) eqn:Hhi.
        { apply Z.leb_le in Hhi; lia. }
        { rewrite signed_last_nbits_eq by lia.
          reflexivity. }
    + rewrite Zlength_app.
      simpl.
      match goal with
      | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
      end.
      lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_2 : p161_solve_entail_wit_4_2.
Proof.
  pre_process.
  replace (Znth i (app l (cons 0 nil)) 0) with (Znth i l 0) in * by (rewrite app_Znth1; lia).
  Exists (out_prefix_2 ++ Znth i l 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (out_prefix_2 ++ Znth i l 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - entailer!.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hpref : forall t : Z, 0 <= t < i -> Znth t out_prefix_2 0 = flip_char (Znth t l 0) |- _ =>
            apply Hpref; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        unfold flip_char, is_lower_zb, is_upper_zb.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hlo.
        { apply Z.leb_le in Hlo; lia. }
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hmid.
        2: { apply Z.leb_nle in Hmid; exfalso; apply Hmid; lia. }
        destruct (Z.leb (Znth i l 0) 90) eqn:Hhi.
        { apply Z.leb_le in Hhi; lia. }
        { reflexivity. }
    + rewrite Zlength_app.
      simpl.
      match goal with
      | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
      end.
      lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_3 : p161_solve_entail_wit_4_3.
Proof.
  pre_process.
  replace (Znth i (app l (cons 0 nil)) 0) with (Znth i l 0) in * by (rewrite app_Znth1; lia).
  Exists (out_prefix_2 ++ signed_last_nbits (Znth i l 0) 8 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (out_prefix_2 ++ signed_last_nbits (Znth i l 0) 8 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - entailer!.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hpref : forall t : Z, 0 <= t < i -> Znth t out_prefix_2 0 = flip_char (Znth t l 0) |- _ =>
            apply Hpref; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        unfold flip_char, is_lower_zb, is_upper_zb.
        assert (Hrange : 0 <= Znth i l 0 <= 127).
        {
          match goal with
          | Har : ascii_range l |- _ => apply Har; lia
          end.
        }
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hlo.
        { apply Z.leb_le in Hlo; lia. }
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hmid.
        { apply Z.leb_le in Hmid; lia. }
        rewrite signed_last_nbits_eq by lia.
        reflexivity.
    + rewrite Zlength_app.
      simpl.
      match goal with
      | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
      end.
      lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_4 : p161_solve_entail_wit_4_4.
Proof.
  pre_process.
  replace (Znth i (app l (cons 0 nil)) 0) with (Znth i l 0) in * by (rewrite app_Znth1; lia).
  Exists (out_prefix_2 ++ (Znth i l 0 - 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (out_prefix_2 ++ (Znth i l 0 - 32) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - entailer!.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hpref : forall t : Z, 0 <= t < i -> Znth t out_prefix_2 0 = flip_char (Znth t l 0) |- _ =>
            apply Hpref; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        unfold flip_char, is_lower_zb, is_upper_zb.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hlo.
        2: { apply Z.leb_nle in Hlo; exfalso; apply Hlo; lia. }
        destruct (Z.leb (Znth i l 0) 122) eqn:Hhi.
        { reflexivity. }
        { apply Z.leb_nle in Hhi; exfalso; apply Hhi; lia. }
    + rewrite Zlength_app.
      simpl.
      match goal with
      | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
      end.
      lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_5 : p161_solve_entail_wit_4_5.
Proof.
  pre_process.
  replace (Znth i (app l (cons 0 nil)) 0) with (Znth i l 0) in * by (rewrite app_Znth1; lia).
  Exists (out_prefix_2 ++ (Znth i l 0 + 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (out_prefix_2 ++ (Znth i l 0 + 32) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - entailer!.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hpref : forall t : Z, 0 <= t < i -> Znth t out_prefix_2 0 = flip_char (Znth t l 0) |- _ =>
            apply Hpref; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        unfold flip_char, is_lower_zb, is_upper_zb.
        destruct (Z.leb 97 (Znth i l 0)) eqn:Hlo.
        { apply Z.leb_le in Hlo; lia. }
        destruct (Z.leb 65 (Znth i l 0)) eqn:Hmid.
        2: { apply Z.leb_nle in Hmid; exfalso; apply Hmid; lia. }
        destruct (Z.leb (Znth i l 0) 90) eqn:Hhi.
        { reflexivity. }
        { apply Z.leb_nle in Hhi; exfalso; apply Hhi; lia. }
    + rewrite Zlength_app.
      simpl.
      match goal with
      | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
      end.
      lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_5 : p161_solve_entail_wit_5.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg out (len + 1)).
  rewrite (CharArray.full_empty out 0).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - entailer!.
Qed.

Lemma proof_of_p161_solve_entail_wit_6 : p161_solve_entail_wit_6.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ Znth (len - 1 - i) (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (out_prefix_2 ++ Znth (len - 1 - i) (app l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - entailer!.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hpref : forall t : Z, 0 <= t < i -> Znth t out_prefix_2 0 = Znth (len - 1 - t) l 0 |- _ =>
            apply Hpref; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2.
        2: {
          match goal with
          | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen; lia
          end.
        }
        match goal with
        | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
        end.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        reflexivity.
    + rewrite Zlength_app.
      simpl.
      match goal with
      | Hlen : Zlength out_prefix_2 = i |- _ => rewrite Hlen
      end.
      lia.
Qed.

Lemma proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p161_solve_return_wit_2 : p161_solve_return_wit_2.
Proof. Admitted. 
