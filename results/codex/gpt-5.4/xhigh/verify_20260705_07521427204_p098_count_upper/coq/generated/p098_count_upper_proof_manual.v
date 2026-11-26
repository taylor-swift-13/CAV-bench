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
From SimpleC.EE.CAV.verify_20260705_07521427204_p098_count_upper Require Import p098_count_upper_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p098_count_upper.
Local Open Scope sac.

Lemma proof_of_p098_count_upper_entail_wit_1 : p098_count_upper_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel ((( &( "n" ) )) # Int  |-> len).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    unfold count_upper_even_upto.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    match goal with
    | Hlen : Zlength l = len |- _ =>
        assert (HiRange : 0 <= i < Zlength l) by (rewrite Hlen; lia)
    end.
    repeat match goal with
    | Hch : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
        rewrite app_Znth1 in Hch by exact HiRange
    end.
    match goal with
    | Hcount : count = count_upper_even_upto i l |- _ => rewrite Hcount
    end.
    unfold count_upper_even_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    repeat rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    match goal with
    | Hch : Znth i l 0 = _ |- _ => rewrite Hch
    end.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    match goal with
    | Hlen : Zlength l = len |- _ =>
        assert (HiRange : 0 <= i < Zlength l) by (rewrite Hlen; lia)
    end.
    repeat match goal with
    | Hch : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
        rewrite app_Znth1 in Hch by exact HiRange
    end.
    match goal with
    | Hcount : count = count_upper_even_upto i l |- _ => rewrite Hcount
    end.
    unfold count_upper_even_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    repeat rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    match goal with
    | Hch : Znth i l 0 = _ |- _ => rewrite Hch
    end.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    match goal with
    | Hlen : Zlength l = len |- _ =>
        assert (HiRange : 0 <= i < Zlength l) by (rewrite Hlen; lia)
    end.
    repeat match goal with
    | Hch : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
        rewrite app_Znth1 in Hch by exact HiRange
    end.
    match goal with
    | Hcount : count = count_upper_even_upto i l |- _ => rewrite Hcount
    end.
    unfold count_upper_even_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    repeat rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    match goal with
    | Hch : Znth i l 0 = _ |- _ => rewrite Hch
    end.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    match goal with
    | Hlen : Zlength l = len |- _ =>
        assert (HiRange : 0 <= i < Zlength l) by (rewrite Hlen; lia)
    end.
    repeat match goal with
    | Hch : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
        rewrite app_Znth1 in Hch by exact HiRange
    end.
    match goal with
    | Hcount : count = count_upper_even_upto i l |- _ => rewrite Hcount
    end.
    unfold count_upper_even_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    repeat rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    match goal with
    | Hch : Znth i l 0 = _ |- _ => rewrite Hch
    end.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    match goal with
    | Hlen : Zlength l = len |- _ =>
        assert (HiRange : 0 <= i < Zlength l) by (rewrite Hlen; lia)
    end.
    repeat match goal with
    | Hch : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
        rewrite app_Znth1 in Hch by exact HiRange
    end.
    match goal with
    | Hcount : count = count_upper_even_upto i l |- _ => rewrite Hcount
    end.
    unfold count_upper_even_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    repeat rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    match goal with
    | Hch : Znth i l 0 = _ |- _ => rewrite Hch
    end.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    match goal with
    | Hlen : Zlength l = len |- _ =>
        assert (HiRange : 0 <= i < Zlength l) by (rewrite Hlen; lia)
    end.
    repeat match goal with
    | Hch : context [Znth i (l ++ 0 :: nil) 0] |- _ =>
        rewrite app_Znth1 in Hch by exact HiRange
    end.
    match goal with
    | Hcount : count = count_upper_even_upto i l |- _ => rewrite Hcount
    end.
    unfold count_upper_even_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    repeat rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    repeat match goal with
    | Hneq : _ <> _ |- _ =>
        apply Z.eqb_neq in Hneq;
        rewrite Hneq
    end.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    match goal with
    | Hcount : count = count_upper_even_upto i l |- _ => rewrite Hcount
    end.
    unfold count_upper_even_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    repeat rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hodd : i % 2 <> 0 |- _ =>
        apply Z.eqb_neq in Hodd;
        rewrite Hodd
    end.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_return_wit_1 : p098_count_upper_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      try lia.
      try assumption.
      match goal with
      | Hge : i >= len, Hle : i <= len |- _ =>
          assert (HiEq : i = len) by lia;
          subst i
      end.
      unfold problem_98_spec.
      match goal with
      | Hcount : count = count_upper_even_upto len l,
        Hlen : Zlength l = len |- _ =>
          rewrite Hcount;
          rewrite <- Hlen
      end.
      assert (Hfrom_app : forall l1 start l2,
        count_upper_even_from start (l1 ++ l2) =
        count_upper_even_from start l1 + count_upper_even_from (start + Zlength l1) l2).
      {
        induction l1 as [|x xs IH]; intros start l2.
        - simpl.
          rewrite Z.add_0_r.
          reflexivity.
        - simpl.
          rewrite IH.
          rewrite Zlength_cons.
          replace (start + Z.succ (Zlength xs)) with ((start + 1) + Zlength xs) by lia.
          rewrite Z.add_assoc.
          reflexivity.
      }
      assert (Hprefix : forall n,
        Z.of_nat n <= Zlength l ->
        count_upper_even_upto_nat n l = count_upper_even_from 0 (sublist 0 (Z.of_nat n) l)).
      {
        induction n as [|n IH]; intros Hle.
        - simpl.
          reflexivity.
        - simpl count_upper_even_upto_nat.
          rewrite IH by lia.
          assert (HiRange : 0 <= Z.of_nat n < Zlength l) by lia.
          assert (Hsplit :
            sublist 0 (Z.of_nat (S n)) l =
            sublist 0 (Z.of_nat n) l ++ sublist (Z.of_nat n) (Z.of_nat (S n)) l).
          {
            replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
            apply sublist_split; lia.
          }
          rewrite Hsplit.
          replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
          rewrite (sublist_single 0 (Z.of_nat n) l) by exact HiRange.
          rewrite Hfrom_app.
          assert (Hlenpref : Zlength (sublist 0 (Z.of_nat n) l) = Z.of_nat n).
          { apply Zlength_sublist0; lia. }
          rewrite Hlenpref.
          simpl.
          replace (0 + Z.of_nat n) with (Z.of_nat n) by lia.
          rewrite Z.add_0_r.
          destruct (andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l 0)));
            lia.
      }
      specialize (Hprefix (Z.to_nat (Zlength l))).
      assert (Hle : Z.of_nat (Z.to_nat (Zlength l)) <= Zlength l).
      { rewrite Z2Nat.id by apply Zlength_nonneg; lia. }
      specialize (Hprefix Hle).
      rewrite Z2Nat.id in Hprefix by apply Zlength_nonneg.
      rewrite sublist_self in Hprefix by reflexivity.
      exact Hprefix.
Qed.
