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
From SimpleC.EE.CAV.verify_20260614_05354515678_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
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
  - entailer!.
    subst retval.
    rewrite Z.quot_div_nonneg by lia.
    pose proof (Z.mul_div_le len 3) as Hdiv.
    lia.
  - entailer!.
    subst retval.
    apply Z.le_trans with 0; [lia |].
    apply Z.mul_nonneg_nonneg.
    + apply Z.quot_pos; lia.
    + lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_1 : p038_decode_cyclic_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  Exists (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_2 (len + 1)).
    rewrite (CharArray.full_empty retval_2 0).
    entailer!.
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. unfold full_decode_len. reflexivity.
    + dump_pre_spatial.
      apply Z.mul_nonneg_nonneg.
      * apply Z.quot_pos; lia.
      * lia.
    + dump_pre_spatial.
      rewrite Z.quot_div_nonneg by lia.
      pose proof (Z.mul_div_le len 3) as Hdiv.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. intros k Hk. lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_2 : p038_decode_cyclic_entail_wit_2.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hdiv3 : forall j, 0 <= j -> (j + 1) % 3 = 1 -> exists q0, j = 3 * q0).
      {
        intros j Hj Hjmod.
        remember (j / 3) as q.
        remember (j mod 3) as r.
        assert (Hdivj : j = 3 * q + r).
        {
          subst q r.
          pose proof (Z.div_mod j 3 ltac:(lia)) as Hdiv.
          lia.
        }
        assert (Hrange : 0 <= r < 3).
        {
          subst r.
          apply Z.mod_pos_bound; lia.
        }
        rewrite Hdivj in Hjmod.
        replace (3 * q + r + 1) with ((r + 1) + q * 3) in Hjmod by lia.
        replace (((r + 1) + q * 3) mod 3) with ((r + 1) mod 3) in Hjmod.
        2: { symmetry. apply Z_mod_plus_full. }
        destruct (Z.eq_dec r 0) as [Hr0 | Hneq].
        - exists q. lia.
        - assert (Hr12 : r = 1 \/ r = 2) by lia.
          destruct Hr12 as [Hr1 | Hr2].
          + exfalso. rewrite Hr1 in Hjmod. vm_compute in Hjmod. inversion Hjmod.
          + exfalso. rewrite Hr2 in Hjmod. vm_compute in Hjmod. inversion Hjmod.
      }
      destruct (Hdiv3 i H11 H) as [q0 Hi_eq].
      assert (Hi2_lt : i + 2 < 3 * (len / 3)).
      {
        rewrite H8 in H0.
        rewrite Z.quot_div_nonneg in H0 by lia.
        rewrite Hi_eq in H0.
        lia.
      }
      pose proof (Z.mul_div_le len 3) as Hdivlen.
      lia.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_3 : p038_decode_cyclic_entail_wit_3.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial.
      destruct (Z.eq_dec i 0) as [-> | Hneq]; lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_4_1 : p038_decode_cyclic_entail_wit_4_1.
Proof.
  pre_process.
  Exists (out_l_2 ++ Znth (i + 2) (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (out_l_2 ++ Znth (i + 2) (app l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * assert (Hrange : 0 <= i + 2 /\ i + 2 < len).
        {
          assert (Hi_mod0 : i mod 3 = 0).
          {
            match goal with
            | Hmod : ((i + 1) mod 3 = 1) |- _ =>
                assert (Htmp : (i + 1) mod 3 = ((i mod 3) + 1) mod 3).
                { rewrite Z.add_mod by lia. rewrite Z.mod_small by lia. reflexivity. }
                rewrite Htmp in Hmod.
                pose proof (Z.mod_pos_bound i 3 ltac:(lia)) as Hrange.
                lia
            end
          }
          match goal with
          | Hfull : full = full_decode_len len |- _ =>
              unfold full_decode_len in Hfull;
              pose proof (Z_div_mod_eq_full i 3) as Hdivi;
              lia
          end
        }
        destruct Hrange as [Hi2_lo Hi2_hi].
        rewrite app_Znth2 by (rewrite Zlength_correct; simpl; lia).
        rewrite Z.sub_diag.
        rewrite Znth0_cons.
        unfold decode_char, decode_source_index.
        match goal with
        | Hfull : full = full_decode_len len |- _ =>
            rewrite Z.ltb_lt by (rewrite <- Hfull; lia)
        end.
        destruct (Z.eqb_spec ((i + 1) mod 3) 1); [|lia].
        rewrite app_Znth1 by lia.
        reflexivity.
      * rewrite app_Znth1 by (rewrite Zlength_correct; simpl; lia).
        match goal with
        | Hrel : forall k_4 : Z, _ |- _ =>
            apply Hrel; lia
        end
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_4_2 : p038_decode_cyclic_entail_wit_4_2.
Proof.
  pre_process.
  Exists (out_l_2 ++ Znth (i - 1) (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (out_l_2 ++ Znth (i - 1) (app l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * rewrite app_Znth2 by (rewrite Zlength_correct; simpl; lia).
        rewrite Z.sub_diag.
        rewrite Znth0_cons.
        unfold decode_char, decode_source_index.
        match goal with
        | Hfull : full = full_decode_len len |- _ =>
            rewrite Z.ltb_lt by (rewrite <- Hfull; lia)
        end.
        destruct (Z.eqb_spec ((i + 1) mod 3) 1); [lia|].
        rewrite app_Znth1 by lia.
        reflexivity.
      * rewrite app_Znth1 by (rewrite Zlength_correct; simpl; lia).
        match goal with
        | Hrel : forall k_4 : Z, _ |- _ =>
            apply Hrel; lia
        end
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_4_3 : p038_decode_cyclic_entail_wit_4_3.
Proof.
  pre_process.
  Exists (out_l_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (out_l_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * rewrite app_Znth2 by (rewrite Zlength_correct; simpl; lia).
        rewrite Z.sub_diag.
        rewrite Znth0_cons.
        unfold decode_char, decode_source_index.
        match goal with
        | Hfull : full = full_decode_len len |- _ =>
            rewrite Z.ltb_ge by (rewrite <- Hfull; lia)
        end.
        rewrite app_Znth1 by lia.
        reflexivity.
      * rewrite app_Znth1 by (rewrite Zlength_correct; simpl; lia).
        match goal with
        | Hrel : forall k_2 : Z, _ |- _ =>
            apply Hrel; lia
        end
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p038_decode_cyclic_return_wit_1 : p038_decode_cyclic_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - rewrite CharArray.undef_seg_empty.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      assert (Hsrc_range : forall k, 0 <= k < len -> 0 <= decode_source_index len k < len).
      {
        intros k Hk.
        unfold decode_source_index, full_decode_len.
        destruct (Z.ltb_spec k ((len ÷ 3) * 3)).
        - destruct (Z.eqb_spec ((k + 1) mod 3) 1).
          + assert (Hk_mod0 : k mod 3 = 0).
            {
              assert (Htmp : (k + 1) mod 3 = ((k mod 3) + 1) mod 3).
              { rewrite Z.add_mod by lia. rewrite Z.mod_small by lia. reflexivity. }
              rewrite Htmp in Heqb.
              pose proof (Z.mod_pos_bound k 3 ltac:(lia)) as Hrange.
              lia
            }
            pose proof (Z_div_mod_eq_full k 3) as Hdivk.
            lia.
          + destruct (Z.eq_dec k 0) as [->|Hneq]; lia.
        - lia.
      }
      match goal with
      | Hrel : forall k_4 : Z, _ |- _ =>
          intros k Hk;
          specialize (Hrel k Hk);
          rewrite Hrel;
          unfold decode_char;
          pose proof (Hsrc_range k Hk) as Hrange;
          match goal with
          | Hnz : forall k_3 : Z, _ |- _ =>
              apply Hnz; lia
          end
      end
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      unfold problem_38_spec.
      assert (Hstrlen : forall xs, String.length (string_of_list xs) = Z.to_nat (Zlength xs)).
      {
        intros xs.
        induction xs as [|x xs IH]; simpl; lia.
      }
      assert (Hgetchar : forall xs k,
                0 <= k < Zlength xs ->
                get_char (string_of_list xs) (Z.to_nat k) = ascii_of (Znth k xs 0)).
      {
        intros xs.
        induction xs as [|x xs IH]; intros k Hk.
        - simpl in Hk. lia.
        - simpl in Hk.
          destruct (Z.eq_dec k 0) as [-> | Hneq].
          + simpl. rewrite Znth0_cons. reflexivity.
          + assert (0 < k) by lia.
            rewrite Znth_cons by lia.
            replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia.
            simpl.
            apply IH.
            lia.
      }
      split.
      * rewrite !Hstrlen. lia.
      * intros k Hk.
        assert (Hkz : 0 <= Z.of_nat k < len).
        {
          rewrite <- Hstrlen in Hk.
          lia.
        }
        assert (Hsrc_range : forall j, 0 <= j < len -> 0 <= decode_source_index len j < len).
        {
          intros j Hj.
          unfold decode_source_index, full_decode_len.
          destruct (Z.ltb_spec j ((len ÷ 3) * 3)).
          - destruct (Z.eqb_spec ((j + 1) mod 3) 1).
            + assert (Hj_mod0 : j mod 3 = 0).
              {
                assert (Htmp : (j + 1) mod 3 = ((j mod 3) + 1) mod 3).
                { rewrite Z.add_mod by lia. rewrite Z.mod_small by lia. reflexivity. }
                rewrite Htmp in Heqb.
                pose proof (Z.mod_pos_bound j 3 ltac:(lia)) as Hrange.
                lia
              }
              pose proof (Z_div_mod_eq_full j 3) as Hdivj.
              lia.
            + destruct (Z.eq_dec j 0) as [->|Hneq]; lia.
          - lia.
        }
        assert (Hdecode_nat :
                  Z.of_nat (decode_cyclic_source_index (String.length (string_of_list l)) k) =
                  decode_source_index len (Z.of_nat k)).
        {
          rewrite Hstrlen in Hk.
          unfold decode_cyclic_source_index, decode_source_index, full_decode_len.
          assert (Hfull_nat :
                    Z.of_nat ((Z.to_nat len / 3 * 3)%nat) = ((len ÷ 3) * 3)).
          {
            rewrite Nat2Z.inj_mul.
            rewrite Nat2Z.inj_div by lia.
            rewrite Z2Nat.id by lia.
            reflexivity.
          }
          destruct (Nat.ltb_spec k ((Z.to_nat len / 3 * 3)%nat)).
          - rewrite Z.ltb_lt.
            2: rewrite <- Hfull_nat; lia.
            destruct (Nat.eqb_spec ((k + 1) mod 3)%nat 1%nat).
            + destruct (Z.eqb_spec ((Z.of_nat k + 1) mod 3) 1).
              * lia.
              * exfalso.
                apply n.
                apply Nat2Z.inj.
                rewrite Nat2Z.inj_mod by lia.
                lia.
            + destruct (Z.eqb_spec ((Z.of_nat k + 1) mod 3) 1).
              * exfalso.
                apply n.
                apply Nat2Z.inj.
                rewrite Nat2Z.inj_mod by lia.
                lia.
              * lia.
          - rewrite Z.ltb_ge.
            2: rewrite <- Hfull_nat; lia.
            lia.
        }
        rewrite (Hgetchar out_l_2 (Z.of_nat k)).
        2: lia.
        rewrite (Hgetchar l (Z.of_nat (decode_cyclic_source_index (String.length (string_of_list l)) k))).
        2: {
          rewrite Hdecode_nat.
          pose proof (Hsrc_range (Z.of_nat k) Hkz).
          rewrite <- Hstrlen.
          lia.
        }
        match goal with
        | Hrel : forall k_4 : Z, _ |- _ =>
            specialize (Hrel (Z.of_nat k));
            assert (0 <= Z.of_nat k < len) by lia;
            specialize (Hrel H0);
            rewrite Hrel
        end.
        unfold decode_char.
        rewrite <- Hdecode_nat.
        reflexivity.
Qed.
