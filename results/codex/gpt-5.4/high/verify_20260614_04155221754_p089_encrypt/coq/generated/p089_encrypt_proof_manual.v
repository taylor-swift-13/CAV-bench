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
From SimpleC.EE.CAV.verify_20260614_04155221754_p089_encrypt Require Import p089_encrypt_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p089_encrypt.
Local Open Scope sac.

Lemma proof_of_p089_encrypt_safety_wit_4 : p089_encrypt_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (97 <= Znth i l 0 <= 122) as Hzi.
    {
      match goal with
      | Hlower : forall k : Z, ((0 <= k /\ k < len) -> _) |- _ =>
          specialize (Hlower i);
          assert (0 <= i < len) as Hi by lia;
          specialize (Hlower Hi);
          exact Hlower
      end.
    }
    assert (Hi_l : i < Zlength l).
    {
      destruct (Z_lt_ge_dec i (Zlength l)) as [Hi_l | Hi_ge]; [exact Hi_l |].
      unfold Znth in Hzi.
      rewrite nth_overflow in Hzi.
      2: {
        rewrite Zlength_correct in Hi_ge.
        lia.
      }
      lia.
    }
    assert (0 <= (((((Znth i (app l (0 :: nil)) 0) + 4) - 97) % 26)) < 26) as Hmod.
    {
      rewrite app_Znth1 by lia.
      apply Z.rem_bound_pos; lia.
    }
    assert (97 <= (((((Znth i (app l (0 :: nil)) 0) + 4) - 97) % 26) + 97) <= 122) as Henc by lia.
    assert (122 <= INT_MAX /\ INT_MIN <= 97) as Hint.
    {
      change (122 <= Int.max_signed /\ Int.min_signed <= 97).
      change Int.max_signed with 2147483647.
      change Int.min_signed with (-2147483648).
      lia.
    }
    destruct Henc as [_ Henc_hi].
    destruct Hint as [Hint_hi _].
    change INT_MAX with Int.max_signed.
    eapply Z.le_trans; [exact Henc_hi | exact Hint_hi].
  - dump_pre_spatial.
    assert (97 <= Znth i l 0 <= 122) as Hzi.
    {
      match goal with
      | Hlower : forall k : Z, ((0 <= k /\ k < len) -> _) |- _ =>
          specialize (Hlower i);
          assert (0 <= i < len) as Hi by lia;
          specialize (Hlower Hi);
          exact Hlower
      end.
    }
    assert (Hi_l : i < Zlength l).
    {
      destruct (Z_lt_ge_dec i (Zlength l)) as [Hi_l | Hi_ge]; [exact Hi_l |].
      unfold Znth in Hzi.
      rewrite nth_overflow in Hzi.
      2: {
        rewrite Zlength_correct in Hi_ge.
        lia.
      }
      lia.
    }
    assert (0 <= (((((Znth i (app l (0 :: nil)) 0) + 4) - 97) % 26)) < 26) as Hmod.
    {
      rewrite app_Znth1 by lia.
      apply Z.rem_bound_pos; lia.
    }
    assert (97 <= (((((Znth i (app l (0 :: nil)) 0) + 4) - 97) % 26) + 97) <= 122) as Henc by lia.
    assert (122 <= INT_MAX /\ INT_MIN <= 97) as Hint.
    {
      change (122 <= Int.max_signed /\ Int.min_signed <= 97).
      change Int.max_signed with 2147483647.
      change Int.min_signed with (-2147483648).
      lia.
    }
    destruct Henc as [Henc_lo _].
    destruct Hint as [_ Hint_lo].
    change INT_MIN with Int.min_signed.
    eapply Z.le_trans; [exact Hint_lo | exact Henc_lo].
Qed.

Lemma proof_of_p089_encrypt_safety_wit_6 : p089_encrypt_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (97 <= Znth i l 0 <= 122) as Hzi.
    {
      match goal with
      | Hlower : forall k : Z, ((0 <= k /\ k < len) -> _) |- _ =>
          specialize (Hlower i);
          assert (0 <= i < len) as Hi by lia;
          specialize (Hlower Hi);
          exact Hlower
      end.
    }
    assert (Hi_l : i < Zlength l).
    {
      destruct (Z_lt_ge_dec i (Zlength l)) as [Hi_l | Hi_ge]; [exact Hi_l |].
      unfold Znth in Hzi.
      rewrite nth_overflow in Hzi.
      2: {
        rewrite Zlength_correct in Hi_ge.
        lia.
      }
      lia.
    }
    change INT_MAX with Int.max_signed.
    change Int.max_signed with 2147483647.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (97 <= Znth i l 0 <= 122) as Hzi.
    {
      match goal with
      | Hlower : forall k : Z, ((0 <= k /\ k < len) -> _) |- _ =>
          specialize (Hlower i);
          assert (0 <= i < len) as Hi by lia;
          specialize (Hlower Hi);
          exact Hlower
      end.
    }
    assert (Hi_l : i < Zlength l).
    {
      destruct (Z_lt_ge_dec i (Zlength l)) as [Hi_l | Hi_ge]; [exact Hi_l |].
      unfold Znth in Hzi.
      rewrite nth_overflow in Hzi.
      2: {
        rewrite Zlength_correct in Hi_ge.
        lia.
      }
      lia.
    }
    change INT_MIN with Int.min_signed.
    change Int.min_signed with (-2147483648).
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_7 : p089_encrypt_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (97 <= Znth i l 0 <= 122) as Hzi.
    {
      match goal with
      | Hlower : forall k : Z, ((0 <= k /\ k < len) -> _) |- _ =>
          specialize (Hlower i);
          assert (0 <= i < len) as Hi by lia;
          specialize (Hlower Hi);
          exact Hlower
      end.
    }
    assert (Hi_l : i < Zlength l).
    {
      destruct (Z_lt_ge_dec i (Zlength l)) as [Hi_l | Hi_ge]; [exact Hi_l |].
      unfold Znth in Hzi.
      rewrite nth_overflow in Hzi.
      2: {
        rewrite Zlength_correct in Hi_ge.
        lia.
      }
      lia.
    }
    change INT_MAX with Int.max_signed.
    change Int.max_signed with 2147483647.
    rewrite app_Znth1 by lia.
    lia.
  - dump_pre_spatial.
    assert (97 <= Znth i l 0 <= 122) as Hzi.
    {
      match goal with
      | Hlower : forall k : Z, ((0 <= k /\ k < len) -> _) |- _ =>
          specialize (Hlower i);
          assert (0 <= i < len) as Hi by lia;
          specialize (Hlower Hi);
          exact Hlower
      end.
    }
    assert (Hi_l : i < Zlength l).
    {
      destruct (Z_lt_ge_dec i (Zlength l)) as [Hi_l | Hi_ge]; [exact Hi_l |].
      unfold Znth in Hzi.
      rewrite nth_overflow in Hzi.
      2: {
        rewrite Zlength_correct in Hi_ge.
        lia.
      }
      lia.
    }
    change INT_MIN with Int.min_signed.
    change Int.min_signed with (-2147483648).
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_1 : p089_encrypt_entail_wit_1.
Proof.
  pre_process.
  assert (Hlower : forall k, 0 <= k < len -> 97 <= Znth k l 0 <= 122).
  {
    revert H5 H6 H7.
    induction l as [|a tl IH]; intros Hlen Hpre Har k Hk.
    - exfalso.
      simpl in Hlen.
      subst len.
      destruct Hk as [Hk_lo Hk_hi].
      lia.
    - simpl in Hpre.
      destruct Hpre as [Ha Hpre].
      rewrite Zlength_cons in Hlen.
      destruct (Z.eq_dec k 0) as [-> | Hneq].
      + assert (Hrange : 0 <= a < 256).
        {
          assert (0 <= 0 < Zlength (a :: tl)) by (rewrite Hlen; lia).
          specialize (Har 0 H).
          rewrite Znth0_cons in Har.
          exact Har.
        }
        unfold is_lowercase_ascii in Ha.
        unfold ascii_of in Ha.
        assert (Hnat : nat_of_ascii (ascii_of_nat (Z.to_nat a)) = Z.to_nat a).
        {
          apply nat_ascii_embedding.
          apply Z2Nat.inj_lt; lia.
        }
        rewrite Hnat in Ha.
        vm_compute in Ha.
        destruct Ha as [Ha_lo Ha_hi].
        apply Nat2Z.inj_le in Ha_lo.
        apply Nat2Z.inj_le in Ha_hi.
        rewrite Z2Nat.id in Ha_lo by lia.
        rewrite Z2Nat.id in Ha_hi by lia.
        lia.
      + assert (Hk' : 0 <= k - 1 < len - 1) by lia.
        assert (Har_tl : ascii_range tl).
        {
          intros j Hj.
          assert (0 <= j + 1 < Zlength (a :: tl)) by (rewrite Hlen; lia).
          specialize (Har (j + 1) H).
          rewrite Znth_cons in Har by lia.
          exact Har.
        }
        replace (len - 1) with (Zlength tl) in Hk' by lia.
        rewrite Znth_cons by lia.
        eapply IH; eauto.
  }
  Exists (@nil Z).
  split_pure_spatial.
  - rewrite CharArray.full_empty.
    entailer!.
    apply CharArray.undef_full_to_undef_seg.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      intros k Hk.
      apply Hlower; lia.
    + dump_pre_spatial.
      intros k Hk.
      lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      unfold problem_89_spec.
      rewrite Zsublist_nil by lia.
      simpl.
      constructor.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_2 : p089_encrypt_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_l).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      rewrite app_Znth1 by lia.
      unfold encrypt_char.
      reflexivity.
    + dump_pre_spatial.
      rewrite app_Znth1 by lia.
      assert (0 <= Z.rem ((Znth i l 0 + 4) - 97) 26 < 26) as Hrem.
      { apply Z.rem_bound_pos; lia. }
      lia.
    + dump_pre_spatial.
      rewrite app_Znth1 by lia.
      assert (0 <= Z.rem ((Znth i l 0 + 4) - 97) 26 < 26) as Hrem.
      { apply Z.rem_bound_pos; lia. }
      lia.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_3 : p089_encrypt_entail_wit_3.
Proof.
  pre_process.
  assert (Hstring_app :
    forall xs ys,
      list_ascii_of_string (string_of_list (xs ++ ys)) =
      list_ascii_of_string (string_of_list xs) ++
      list_ascii_of_string (string_of_list ys)).
  {
    induction xs as [|x xs IH]; intros ys; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  }
  assert (Hchar_encrypt :
    forall z,
      97 <= z <= 122 ->
      char_relation (ascii_of z) (ascii_of (encrypt_char z))).
  {
    intros z Hz.
    assert (
      z = 97 \/ z = 98 \/ z = 99 \/ z = 100 \/ z = 101 \/ z = 102 \/
      z = 103 \/ z = 104 \/ z = 105 \/ z = 106 \/ z = 107 \/ z = 108 \/
      z = 109 \/ z = 110 \/ z = 111 \/ z = 112 \/ z = 113 \/ z = 114 \/
      z = 115 \/ z = 116 \/ z = 117 \/ z = 118 \/ z = 119 \/ z = 120 \/
      z = 121 \/ z = 122) as Hz_cases by lia.
    unfold ascii_of, encrypt_char, char_relation.
    destruct Hz_cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | []]]]]]]]]]]]]]]]]]]]]]]]];
      vm_compute; reflexivity.
  }
  Exists (out_l_2 ++ w :: nil).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (out_l_2 ++ w :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * match goal with
        | Hout : forall k_6 : Z, ((0 <= k_6 /\ k_6 < i) -> _) |- _ =>
            specialize (Hout k);
            assert (0 <= k < i) by lia;
            specialize (Hout H);
            exact Hout
        end.
      * assert (k = i) by lia.
        subst k.
        lia.
    + dump_pre_spatial.
      assert (Hsplit :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
      }
      unfold problem_89_spec in *.
      rewrite Hsplit.
      rewrite Hstring_app.
      simpl.
      rewrite Hstring_app.
      simpl.
      apply Forall2_app.
      * assumption.
      * constructor.
        -- match goal with
           | Hw : w = encrypt_char (Znth i l 0) |- _ => rewrite Hw
           end.
           apply Hchar_encrypt.
           match goal with
           | Hlower : forall k_5 : Z, ((0 <= k_5 /\ k_5 < len) -> _) |- _ =>
               specialize (Hlower i);
               assert (0 <= i < len) as Hi by lia;
               specialize (Hlower Hi);
               exact Hlower
           end.
        -- constructor.
Qed.

Lemma proof_of_p089_encrypt_return_wit_1 : p089_encrypt_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - rewrite CharArray.undef_seg_empty.
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (len + 1) (out_l_2 ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | Hout : forall k_5 : Z, ((0 <= k_5 /\ k_5 < len) -> _) |- _ =>
          specialize (Hout k);
          assert (0 <= k < len) by lia;
          specialize (Hout H);
          lia
      end.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      match goal with
      | Hspec : problem_89_spec (sublist 0 len l) out_l_2 |- _ =>
          rewrite (sublist_self l len) in Hspec by assumption;
          exact Hspec
      end.
Qed.
