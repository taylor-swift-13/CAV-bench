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
From SimpleC.EE.CAV.verify_20260719_04163114898_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength retval_2 (retval + 1) l).
  Intros.
  set (outl := sublist 0 retval l).
  set (outz := Znth retval l 0).
  assert (Hl : outl ++ outz :: nil = l).
  {
    replace (outl ++ outz :: nil) with (sublist 0 (retval + 1) l).
    - rewrite (sublist_self l (retval + 1)) by lia.
      reflexivity.
    - rewrite (sublist_split 0 (retval + 1) retval l) by lia.
      rewrite (@sublist_single Z 0 retval l) by lia.
      reflexivity.
  }
  rewrite <- Hl.
  Exists outl.
  Exists outz.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength retval_2 (retval + 1) l).
  Intros.
  set (outl := sublist 0 retval l).
  set (outz := Znth retval l 0).
  assert (Hl : outl ++ outz :: nil = l).
  {
    replace (outl ++ outz :: nil) with (sublist 0 (retval + 1) l).
    - rewrite (sublist_self l (retval + 1)) by lia.
      reflexivity.
    - rewrite (sublist_split 0 (retval + 1) retval l) by lia.
      rewrite (@sublist_single Z 0 retval l) by lia.
      reflexivity.
  }
  rewrite <- Hl.
  Exists outl.
  Exists outz.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3 : p011_string_xor_entail_wit_3.
Proof.
  pre_process.
  Exists out_l_2 out_z_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_4_1 : p011_string_xor_entail_wit_4_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output_p (n + 1)
                (replace_Znth i 48 (app out_l_2 (cons out_z_2 nil)))).
  Intros.
  assert (Hlen_out : Zlength out_l_2 = n).
  {
    dump_pre_spatial.
    rewrite Zlength_replace_Znth in H0.
    rewrite Zlength_app in H0.
    simpl in H0.
    lia.
  }
  Exists (replace_Znth i 48 out_l_2) out_z_2.
  split_pure_spatial.
  - rewrite (replace_Znth_app_l i 48 out_l_2 (cons out_z_2 nil)) by lia.
    cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + intros k [Hk0 Hki].
      destruct (Z_lt_eq_dec k i) as [Hlt | Heq].
      * left.
        split.
        { lazymatch goal with
          | Hpre : forall (k0 : Z), (((0 <= k0) /\ (k0 < i)) ->
                    ((((Znth (k0) (l1) (0)) = (Znth (k0) (l2) (0))) /\
                      ((Znth (k0) (out_l_2) (0)) = 48)) \/
                     (((Znth (k0) (l1) (0)) <> (Znth (k0) (l2) (0))) /\
                      ((Znth (k0) (out_l_2) (0)) = 49)))) |- _ =>
              specialize (Hpre k (conj Hk0 Hlt))
          end.
          all: intros Hpre; destruct Hpre as [[Hl_eq Hout] | [Hl_neq Hout]];
          [exact Hl_eq | rewrite Znth_replace_Znth_Diff by lia; exact Hout]. }
        { rewrite Znth_replace_Znth_Diff by lia.
          lazymatch goal with
          | Hpre : forall (k0 : Z), (((0 <= k0) /\ (k0 < i)) ->
                    ((((Znth (k0) (l1) (0)) = (Znth (k0) (l2) (0))) /\
                      ((Znth (k0) (out_l_2) (0)) = 48)) \/
                     (((Znth (k0) (l1) (0)) <> (Znth (k0) (l2) (0))) /\
                      ((Znth (k0) (out_l_2) (0)) = 49)))) |- _ =>
              specialize (Hpre k (conj Hk0 Hlt))
          end.
          all: intros Hpre; destruct Hpre as [[_ Hout] | [_ Hout]];
          exact Hout. }
      * subst k.
        left.
        split.
        { dump_pre_spatial; lia. }
        { rewrite Znth_replace_Znth_Same by lia.
          reflexivity. }
Qed.

Lemma proof_of_p011_string_xor_entail_wit_4_2 : p011_string_xor_entail_wit_4_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output_p (n + 1)
                (replace_Znth i 49 (app out_l_2 (cons out_z_2 nil)))).
  Intros.
  assert (Hlen_out : Zlength out_l_2 = n).
  {
    dump_pre_spatial.
    rewrite Zlength_replace_Znth in H0.
    rewrite Zlength_app in H0.
    simpl in H0.
    lia.
  }
  Exists (replace_Znth i 49 out_l_2) out_z_2.
  split_pure_spatial.
  - rewrite (replace_Znth_app_l i 49 out_l_2 (cons out_z_2 nil)) by lia.
    cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + intros k [Hk0 Hki].
      destruct (Z_lt_eq_dec k i) as [Hlt | Heq].
      * left.
        split.
        { lazymatch goal with
          | Hpre : forall (k0 : Z), (((0 <= k0) /\ (k0 < i)) ->
                    ((((Znth (k0) (l1) (0)) = (Znth (k0) (l2) (0))) /\
                      ((Znth (k0) (out_l_2) (0)) = 48)) \/
                     (((Znth (k0) (l1) (0)) <> (Znth (k0) (l2) (0))) /\
                      ((Znth (k0) (out_l_2) (0)) = 49)))) |- _ =>
              specialize (Hpre k (conj Hk0 Hlt))
          end.
          all: intros Hpre; destruct Hpre as [[Hl_eq Hout] | [Hl_neq Hout]];
          [exact Hl_eq | rewrite Znth_replace_Znth_Diff by lia; exact Hout]. }
        { rewrite Znth_replace_Znth_Diff by lia.
          lazymatch goal with
          | Hpre : forall (k0 : Z), (((0 <= k0) /\ (k0 < i)) ->
                    ((((Znth (k0) (l1) (0)) = (Znth (k0) (l2) (0))) /\
                      ((Znth (k0) (out_l_2) (0)) = 48)) \/
                     (((Znth (k0) (l1) (0)) <> (Znth (k0) (l2) (0))) /\
                      ((Znth (k0) (out_l_2) (0)) = 49)))) |- _ =>
              specialize (Hpre k (conj Hk0 Hlt))
          end.
          all: intros Hpre; destruct Hpre as [[_ Hout] | [_ Hout]];
          exact Hout. }
      * subst k.
        right.
        split.
        { dump_pre_spatial; lia. }
        { rewrite Znth_replace_Znth_Same by lia.
          reflexivity. }
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2 n_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + intros k Hk.
      lazymatch goal with
      | Hpre : forall (k0 : Z), (((0 <= k0) /\ (k0 < i)) ->
                ((((Znth (k0) (l1) (0)) = (Znth (k0) (l2) (0))) /\
                  ((Znth (k0) (out_l_2) (0)) = 48)) \/
                 (((Znth (k0) (l1) (0)) <> (Znth (k0) (l2) (0))) /\
                  ((Znth (k0) (out_l_2) (0)) = 49)))) |- _ =>
          specialize (Hpre k Hk)
      end.
      all: intros Hpre; destruct Hpre as [[Hl_eq Hout] | [Hl_neq Hout]];
      [left; split; [exact Hl_eq | exact Hout] | right; split; [exact Hl_neq | exact Hout]].
Qed.
