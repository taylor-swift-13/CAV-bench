Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.PeanoNat.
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
From SimpleC.EE.CAV.verify_20260625_1723217306_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p038_decode_cyclic.
Local Open Scope sac.

Lemma proof_of_p038_decode_cyclic_safety_wit_3 : p038_decode_cyclic_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst retval.
    pose proof (Z.quot_rem len 3 ltac:(lia)) as Hqr.
    pose proof (Z.rem_bound_pos len 3 ltac:(lia) ltac:(lia)) as Hrem.
    lia.
  - dump_pre_spatial.
    subst retval.
    assert (0 <= len ÷ 3).
    { apply Z.quot_pos; lia. }
    lia.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_1 : p038_decode_cyclic_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg retval_2 0 (len + 1)).
  - dump_pre_spatial.
    lia.
  - rewrite (CharArray.undef_seg_empty retval_2 0).
    rewrite (CharArray.full_empty retval_2 0).
    split_pure_spatial.
    + cancel ((( &( "n" ) )) # Int  |-> len).
      cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
      cancel (CharArray.undef_seg retval_2 0 (len + 1)).
    + split_pures.
      * dump_pre_spatial. unfold full_decode_len. reflexivity.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial. reflexivity.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial. intros k Hk. lia.
      * dump_pre_spatial. intros k Hk. lia.
      * dump_pre_spatial. intros k Hk. lia.
      * dump_pre_spatial. reflexivity.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_2 : p038_decode_cyclic_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hmod : (i + 1) % 3 = 1,
        Hifull : i < full,
        Hfull : full = full_decode_len len |- _ =>
          unfold full_decode_len in Hfull;
          pose proof (Z.quot_rem (i + 1) 3 ltac:(lia)) as Hqr_i;
          rewrite Hmod in Hqr_i;
          pose proof (Z.quot_rem len 3 ltac:(lia)) as Hqr_len;
          pose proof (Z.rem_bound_pos len 3 ltac:(lia) ltac:(lia)) as Hrem_len;
          lia
      end.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. exact H14.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_3 : p038_decode_cyclic_entail_wit_3.
Proof.
  pre_process.
  assert (Hi_nonzero : i <> 0).
  { intro Hi0.
    subst i.
    rewrite Hi0 in H.
    compute in H.
    contradiction H; reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_5_1 : p038_decode_cyclic_entail_wit_5_1.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth (i + 2) (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
              (app out_l_2 (cons (Znth (i + 2) (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * match goal with
        | Hprev : forall k0 : Z, 0 <= k0 < i -> 0 <= decode_source_index len k0 < len |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        unfold decode_source_index.
        destruct (Z.ltb_spec0 i (full_decode_len len)).
        -- destruct (Z.eqb_spec ((i + 1) % 3) 1); [lia | contradiction].
        -- lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k0 : Z, 0 <= k0 < i -> Znth k0 out_l_2 0 = decode_char len l k0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        unfold decode_char, decode_source_index.
        destruct (Z.ltb_spec0 i (full_decode_len len)).
        -- destruct (Z.eqb_spec ((i + 1) % 3) 1); [| contradiction].
           rewrite app_Znth1 by lia.
           reflexivity.
        -- lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k0 : Z, 0 <= k0 < i -> Znth k0 out_l_2 0 <> 0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall k0 : Z, 0 <= k0 < len -> Znth k0 l 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_5_2 : p038_decode_cyclic_entail_wit_5_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth (i - 1) (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
              (app out_l_2 (cons (Znth (i - 1) (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * match goal with
        | Hprev : forall k0 : Z, 0 <= k0 < i -> 0 <= decode_source_index len k0 < len |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        unfold decode_source_index.
        destruct (Z.ltb_spec0 i (full_decode_len len)).
        -- destruct (Z.eqb_spec ((i + 1) % 3) 1); [contradiction | lia].
        -- lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k0 : Z, 0 <= k0 < i -> Znth k0 out_l_2 0 = decode_char len l k0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        unfold decode_char, decode_source_index.
        destruct (Z.ltb_spec0 i (full_decode_len len)).
        -- destruct (Z.eqb_spec ((i + 1) % 3) 1); [contradiction |].
           rewrite app_Znth1 by lia.
           reflexivity.
        -- lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k0 : Z, 0 <= k0 < i -> Znth k0 out_l_2 0 <> 0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall k0 : Z, 0 <= k0 < len -> Znth k0 l 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
Qed. 

Lemma proof_of_p038_decode_cyclic_entail_wit_5_3 : p038_decode_cyclic_entail_wit_5_3.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
              (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * match goal with
        | Hprev : forall k0 : Z, 0 <= k0 < i -> 0 <= decode_source_index len k0 < len |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        unfold decode_source_index.
        destruct (Z.ltb_spec0 i (full_decode_len len)); lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k0 : Z, 0 <= k0 < i -> Znth k0 out_l_2 0 = decode_char len l k0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        unfold decode_char, decode_source_index.
        destruct (Z.ltb_spec0 i (full_decode_len len)).
        -- lia.
        -- rewrite app_Znth1 by lia.
           reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia.
        match goal with
        | Hprev : forall k0 : Z, 0 <= k0 < i -> Znth k0 out_l_2 0 <> 0 |- _ =>
            apply Hprev; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall k0 : Z, 0 <= k0 < len -> Znth k0 l 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
Qed. 

Lemma proof_of_p038_decode_cyclic_return_wit_1 : p038_decode_cyclic_return_wit_1.
Proof.
  pre_process.
  assert (Hi_len : i = len) by lia.
  subst i.
  Exists out_l_2.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  split_pure_spatial.
  - rewrite Hi_len.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | Hnz : forall k0 : Z, 0 <= k0 < Zlength out_l_2 -> Znth k0 out_l_2 0 <> 0 |- _ =>
          apply Hnz; lia
      end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hstrlen : forall xs : list Z,
                 String.length (string_of_list xs) = length xs).
      { induction xs; simpl; auto. }
      assert (Hget : forall (xs : list Z) (n : nat),
                 (n < length xs)%nat ->
                 get_char (string_of_list xs) n =
                 ascii_of (Znth (Z.of_nat n) xs 0)).
      { induction xs as [| a xs IH]; intros [| n] Hn; simpl in *; try lia.
        - reflexivity.
        - rewrite Znth_cons by lia.
          change (get_char (string_of_list xs) n =
                  ascii_of (Znth (Z.of_nat (S n) - 1) xs 0)).
          replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
          apply IH. lia. }
      assert (Hfull_nat :
                 Z.of_nat ((String.length (string_of_list l) / 3) * 3) =
                 full_decode_len len).
      { rewrite Hstrlen.
        rewrite Nat2Z.inj_mul, Nat2Z.inj_div.
        rewrite <- Zlength_correct.
        match goal with
        | Hlen : Zlength l = len |- _ =>
            rewrite Hlen
        end.
        unfold full_decode_len.
        rewrite zdiv_equiv by lia.
        reflexivity. }
      assert (Hidx :
                forall n : nat,
                  (n < String.length (string_of_list l))%nat ->
                  Z.of_nat
                    (decode_cyclic_source_index
                       (String.length (string_of_list l)) n) =
                  decode_source_index len (Z.of_nat n)).
      { intros n Hn.
        unfold decode_cyclic_source_index, decode_source_index.
        remember ((String.length (string_of_list l) / 3) * 3)%nat as full_nat.
        destruct (n <? full_nat)%nat eqn:Hnfull;
          destruct (Z.ltb_spec0 (Z.of_nat n) (full_decode_len len)).
        - assert (Hmod_conv :
                    Z.of_nat ((n + 1) mod 3) =
                    Z.rem (Z.of_nat n + 1) 3).
          { rewrite Nat2Z.inj_mod, Nat2Z.inj_add.
            simpl.
            rewrite Z.rem_mod_nonneg by lia.
            reflexivity. }
          destruct (((n + 1) mod 3 =? 1)%nat) eqn:Hnatmod;
            destruct (Z.eqb_spec ((Z.of_nat n + 1) % 3) 1).
          + rewrite Nat2Z.inj_add. reflexivity.
          + apply Nat.eqb_eq in Hnatmod.
            lia.
          + apply Nat.eqb_neq in Hnatmod.
            assert (Hnatrem : Z.of_nat ((n + 1) mod 3) = Z.of_nat 1) by (simpl; lia).
            apply Nat2Z.inj in Hnatrem.
            contradiction.
          + apply Nat.eqb_neq in Hnatmod.
            assert (1 <= n)%nat.
            { destruct n; simpl in Hnatmod; lia. }
            rewrite Nat2Z.inj_sub by lia.
            reflexivity.
        - apply Nat.ltb_lt in Hnfull.
          subst full_nat.
          lia.
        - apply Nat.ltb_ge in Hnfull.
          subst full_nat.
          lia.
        - reflexivity. }
      unfold problem_38_spec.
      split.
      * apply Nat2Z.inj.
        rewrite !Hstrlen.
        rewrite <- !Zlength_correct.
        lia.
      * intros n Hn.
        rewrite Hget.
        2: {
          pose proof Hn as Hn_len.
          rewrite Hstrlen in Hn_len.
          apply Nat2Z.inj_lt in Hn_len.
          apply Nat2Z.inj_lt.
          rewrite <- (Zlength_correct out_l_2).
          rewrite <- (Zlength_correct l) in Hn_len.
          lia.
        }
        rewrite Hget.
        2: {
          apply Nat2Z.inj_lt.
          rewrite Hidx by exact Hn.
          match goal with
          | Hsrc : forall k0 : Z, 0 <= k0 < Zlength out_l_2 -> 0 <= decode_source_index len k0 < len |- _ =>
              let Hn_len := fresh "Hn_len" in
              pose proof Hn as Hn_len;
              rewrite Hstrlen in Hn_len;
              apply Nat2Z.inj_lt in Hn_len;
              rewrite <- (Zlength_correct l) in Hn_len;
              pose proof (Hsrc (Z.of_nat n) ltac:(lia))
          end.
          rewrite <- (Zlength_correct l).
          lia.
        }
        match goal with
        | Heq : forall k0 : Z, 0 <= k0 < Zlength out_l_2 -> Znth k0 out_l_2 0 = decode_char len l k0 |- _ =>
            rewrite Heq by (
              let Hn_len := fresh "Hn_len" in
              pose proof Hn as Hn_len;
              rewrite Hstrlen in Hn_len;
              apply Nat2Z.inj_lt in Hn_len;
              rewrite <- (Zlength_correct l) in Hn_len;
              lia)
        end.
        unfold decode_char.
        rewrite Hidx by exact Hn.
        reflexivity.
Qed. 
