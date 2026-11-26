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
From SimpleC.EE.CAV.verify_20260623_060546901_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.

(* === Helper lemmas === *)

Lemma string_of_list_roundtrip : forall (l : list Z),
  list_ascii_of_string (string_of_list l) = map ascii_of l.
Proof. induction l as [| z rest IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma nth_in_standard : forall (l : list Z) (n : nat) (d : Z), (n < length l)%nat -> In (nth n l d) l.
Proof.
  induction l as [| x rest IH]; intros n d H.
  - simpl in H. inversion H.
  - simpl. destruct n. left. reflexivity. right. apply IH. simpl in H. lia.
Qed.

Lemma Znth_in_helper : forall (l : list Z) (i : Z) (d : Z),
  0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros l i d [Hge Hlt]. unfold Znth.
  assert (Hnat : (Z.to_nat i < length l)%nat).
  { assert (Hinj : (Z.to_nat i < Z.to_nat (Zlength l))%nat).
    { apply (proj1 (Z2Nat.inj_lt i (Zlength l) Hge (Zlength_nonneg l))). exact Hlt. }
    pose proof (Zlength_correct l) as Hzc. lia. }
  apply nth_in_standard. exact Hnat.
Qed.

Lemma N_of_nat_lt_256 : forall n, (n < 256)%nat -> (N.of_nat n < 256)%N.
Proof. intros n Hn. zify. lia. Qed.

Lemma nat_of_ascii_of_nat_256 : forall n : nat, (n < 256)%nat -> nat_of_ascii (ascii_of_nat n) = n.
Proof.
  intros n Hn. unfold nat_of_ascii, ascii_of_nat. rewrite N_ascii_embedding.
  apply Nnat.Nat2N.id. apply N_of_nat_lt_256. exact Hn.
Qed.

Lemma ascii_of_inj_256 : forall z1 z2,
  0 <= z1 < 256 -> 0 <= z2 < 256 -> ascii_of z1 = ascii_of z2 -> z1 = z2.
Proof.
  intros z1 z2 [H1a H1b] [H2a H2b] Heq.
  unfold ascii_of in Heq.
  apply f_equal with (f := fun a => Z.of_nat (nat_of_ascii a)) in Heq.
  assert (Hz1 : Z.of_nat (nat_of_ascii (ascii_of_nat (Z.to_nat z1))) = z1).
  { rewrite nat_of_ascii_of_nat_256 by lia. apply Z2Nat.id. exact H1a. }
  assert (Hz2 : Z.of_nat (nat_of_ascii (ascii_of_nat (Z.to_nat z2))) = z2).
  { rewrite nat_of_ascii_of_nat_256 by lia. apply Z2Nat.id. exact H2a. }
  lia.
Qed.

Lemma In_exists_Znth : forall (l : list Z) (z : Z),
  In z l -> exists k, 0 <= k < Zlength l /\ Znth k l 0 = z.
Proof.
  intros l z Hin. induction l as [| x rest IH].
  - inversion Hin.
  - simpl in Hin. destruct Hin as [Hxeq | Hrest].
    + exists 0. split. split; [lia | rewrite Zlength_cons; pose proof (Zlength_nonneg rest); lia].
      unfold Znth. simpl. exact Hxeq.
    + destruct (IH Hrest) as [k [Hk Hzeq]]. exists (k + 1). split.
      split; [lia | rewrite Zlength_cons; pose proof (Zlength_nonneg rest); lia].
      assert (Hkge: 0 <= k) by lia.
      unfold Znth. unfold Znth in Hzeq.
      assert (HZ: Z.to_nat (k + 1) = S (Z.to_nat k)) by (rewrite Z2Nat.inj_add; lia).
      rewrite HZ. simpl. exact Hzeq.
Qed.

Lemma ascii_range_from_in : forall (l : list Z) (z : Z),
  ascii_range l -> In z l -> 0 <= z < 256.
Proof.
  intros l z Har Hin. destruct (In_exists_Znth l z Hin) as [k [Hk Hkz]].
  subst z. unfold ascii_range in Har. destruct (Har k Hk) as [Hge Hlt]. split; [exact Hge | exact Hlt].
Qed.

Lemma in_map_reverse : forall (A B : Type) (f : A -> B) (l : list A) (y : B),
  In y (map f l) -> exists x, In x l /\ f x = y.
Proof.
  intros A B f l y Hin. induction l as [| x rest IH].
  - simpl in Hin. inversion Hin.
  - simpl in Hin. simpl. destruct Hin as [Hxeq | Hrest].
    + exists x. split; [left; reflexivity | exact Hxeq].
    + destruct (IH Hrest) as [x' [Hxin Hxeq]]. exists x'. split; [right; exact Hxin | exact Hxeq].
Qed.

Lemma same_chars_all_In : forall (l0 l1 : list Z) (z : Z),
  same_chars_all l0 l1 -> In z l0 -> In z l1.
Proof.
  intros l0 l1 z Hall Hin.
  unfold same_chars_all, same_chars_prefix in Hall.
  destruct (In_exists_Znth l0 z Hin) as [k [Hk Hkz]]. subst z. apply Hall. exact Hk.
Qed.

Lemma ascii_range_at : forall (l : list Z) (i : Z),
  ascii_range l -> 0 <= i < Zlength l -> 0 <= Znth i l 0 < 256.
Proof. intros l i Har Hir. apply Har. exact Hir. Qed.

Lemma no_zero_forall : forall (l : list Z) (n : Z),
  no_zero l -> Zlength l = n -> forall k, 0 <= k < n -> Znth k l 0 <> 0.
Proof.
  intros l n Hnz Hlen k Hk. unfold no_zero in Hnz. destruct Hnz as [_ H]. rewrite <- Hlen in H. apply H. exact Hk.
Qed.

Lemma no_zero_boundary : forall (l : list Z) (n : Z),
  no_zero l -> Zlength l = n -> Znth 0 l 0 <> 0 /\ Znth (n - 1) l 0 <> 0.
Proof.
  intros l n Hnz Hlen. unfold no_zero in Hnz. destruct Hnz as [Hpos H]. rewrite <- Hlen in H. split; apply H; split; lia.
Qed.

(* === entail_wit_1: loop 1 init === *)
Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process. subst retval. subst retval_2. split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
    cancel ((&( "len0") ) # Int |-> n0).
    cancel ((&( "len1") ) # Int |-> n1).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold same_chars_prefix. intros k Hk. lia.
Qed.

(* === entail_wit_2: loop 1 step === *)
Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold same_chars_prefix in *. intros k Hk.
    destruct (Z_lt_le_dec k i) as [Hklt | Hgeq].
    + match goal with H : forall k0, 0 <= k0 < i -> char_in (Znth k0 l0 0) l1 |- _ => apply (H k); split; [lia | exact Hklt] end.
    + assert (k = i) by lia. subst k. rewrite app_Znth1 in H2 by lia. exact H2.
Qed.

(* === entail_wit_3: loop 1 exit -> loop 2 entry === *)
Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold same_chars_all, same_chars_prefix in *.
    match goal with H : forall k, 0 <= k < ?v -> char_in (Znth k l0 0) l1 |- _ => assert (v = Zlength l0) by lia; subst v; exact H end.
    unfold same_chars_prefix. intros k Hk. lia.
Qed.

(* === entail_wit_4: loop 2 step === *)
Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold same_chars_prefix in *. intros k Hk.
    destruct (Z_lt_le_dec k i) as [Hklt | Hgeq].
    + match goal with H : forall k0, 0 <= k0 < i -> char_in (Znth k0 l1 0) l0 |- _ => apply (H k); split; [lia | exact Hklt] end.
    + assert (k = i) by lia. subst k. rewrite app_Znth1 in H2 by lia. exact H2.
Qed.

(* === return_wit_1: return 1 === *)
Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      assert (Hsc1 : same_chars_all l1 l0).
      { unfold same_chars_all, same_chars_prefix in *.
        match goal with H : forall k, 0 <= k < ?v -> char_in (Znth k l1 0) l0 |- _ => assert (v = Zlength l1) by lia; subst v; exact H end. }
      unfold problem_54_spec, bool_of. rewrite Z.eqb_refl. split.
      * intros _ c. cbv beta. rewrite !string_of_list_roundtrip. split.
        -- intros Hin. apply in_map_reverse in Hin. destruct Hin as [z [Hzl0 Hzeq]].
           rewrite <- Hzeq. apply (in_map ascii_of l1 z).
           match goal with H : same_chars_all l0 l1 |- _ => apply (same_chars_all_In l0 l1 z H Hzl0) end.
        -- intros Hin. apply in_map_reverse in Hin. destruct Hin as [z [Hzl1 Hzeq]].
           rewrite <- Hzeq. apply (in_map ascii_of l0 z).
           exact (same_chars_all_In l1 l0 z Hsc1 Hzl1).
      * intros _. reflexivity.
    + dump_pre_spatial.
      match goal with H : no_zero l0 |- _ => destruct H as [_ Hnz] end.
      match goal with H : Zlength l0 = n0 |- _ => rewrite H in Hnz; exact Hnz end.
    + dump_pre_spatial.
      match goal with H : no_zero l1 |- _ => destruct H as [_ Hnz] end.
      match goal with H : Zlength l1 = n1 |- _ => rewrite H in Hnz; exact Hnz end.
Qed.

(* === return_wit_2: return 0 in loop 2 === *)
Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      unfold problem_54_spec, bool_of.
      assert (Hf : Z.eqb 0 1 = false) by reflexivity. rewrite Hf. split.
      * intros Hc. discriminate Hc.
      * intros HP. exfalso.
        cbv beta in HP. rewrite !string_of_list_roundtrip in HP.
        match goal with
        | H : ~ char_in (Znth i ?ls 0) l0 |- _ =>
          rewrite app_Znth1 in H by (match goal with H' : Zlength l1 = n1 |- _ => rewrite H' end; lia);
          unfold char_in in H
        | H : ~ In (Znth i ?ls 0) l0 |- _ =>
          rewrite app_Znth1 in H by (match goal with H' : Zlength l1 = n1 |- _ => rewrite H' end; lia)
        end.
        assert (Hzin1 : In (Znth i l1 0) l1).
        { apply Znth_in_helper. split; lia. }
        assert (Hzrange : 0 <= Znth i l1 0 < 256).
        { apply ascii_range_at; [assumption | split; lia]. }
        assert (Hin1 : In (ascii_of (Znth i l1 0)) (map ascii_of l1)).
        { apply (in_map ascii_of l1 (Znth i l1 0)). exact Hzin1. }
        assert (Hin0 : In (ascii_of (Znth i l1 0)) (map ascii_of l0)).
        { apply (proj2 (HP (ascii_of (Znth i l1 0)))). exact Hin1. }
        apply in_map_reverse in Hin0.
        destruct Hin0 as [z' [Hz'l0 Hz'eq]].
        assert (Hz'range : 0 <= z' < 256) by (apply (ascii_range_from_in l0 z'); [assumption | exact Hz'l0]).
        apply ascii_of_inj_256 in Hz'eq; try exact Hzrange; try exact Hz'range.
        subst z'. match goal with H : ~ In (Znth i l1 0) l0 |- _ => apply H; exact Hz'l0 end.
    + dump_pre_spatial.
      match goal with H : no_zero l0 |- _ => destruct H as [_ Hnz] end.
      match goal with H : Zlength l0 = n0 |- _ => rewrite H in Hnz; exact Hnz end.
    + dump_pre_spatial.
      match goal with H : no_zero l1 |- _ => destruct H as [_ Hnz] end.
      match goal with H : Zlength l1 = n1 |- _ => rewrite H in Hnz; exact Hnz end.
Qed.

(* === return_wit_3: return 0 in loop 1 === *)
Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (l0 ++ 0 :: nil)).
    cancel (CharArray.full s1_pre (n1 + 1) (l1 ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      unfold problem_54_spec, bool_of.
      assert (Hf : Z.eqb 0 1 = false) by reflexivity. rewrite Hf. split.
      * intros Hc. discriminate Hc.
      * intros HP. exfalso.
        cbv beta in HP. rewrite !string_of_list_roundtrip in HP.
        match goal with
        | H : ~ char_in (Znth i ?ls 0) l1 |- _ =>
          rewrite app_Znth1 in H by (match goal with H' : Zlength l0 = n0 |- _ => rewrite H' end; lia);
          unfold char_in in H
        | H : ~ In (Znth i ?ls 0) l1 |- _ =>
          rewrite app_Znth1 in H by (match goal with H' : Zlength l0 = n0 |- _ => rewrite H' end; lia)
        end.
        assert (Hzin0 : In (Znth i l0 0) l0).
        { apply Znth_in_helper. split; lia. }
        assert (Hzrange : 0 <= Znth i l0 0 < 256).
        { apply ascii_range_at; [assumption | split; lia]. }
        assert (Hin0 : In (ascii_of (Znth i l0 0)) (map ascii_of l0)).
        { apply (in_map ascii_of l0 (Znth i l0 0)). exact Hzin0. }
        assert (Hin1 : In (ascii_of (Znth i l0 0)) (map ascii_of l1)).
        { apply (proj1 (HP (ascii_of (Znth i l0 0)))). exact Hin0. }
        apply in_map_reverse in Hin1.
        destruct Hin1 as [z' [Hz'l1 Hz'eq]].
        assert (Hz'range : 0 <= z' < 256) by (apply (ascii_range_from_in l1 z'); [assumption | exact Hz'l1]).
        apply ascii_of_inj_256 in Hz'eq; try exact Hzrange; try exact Hz'range.
        subst z'. match goal with H : ~ In (Znth i l0 0) l1 |- _ => apply H; exact Hz'l1 end.
    + dump_pre_spatial.
      match goal with H : no_zero l0 |- _ => destruct H as [_ Hnz] end.
      match goal with H : Zlength l0 = n0 |- _ => rewrite H in Hnz; exact Hnz end.
    + dump_pre_spatial.
      match goal with H : no_zero l1 |- _ => destruct H as [_ Hnz] end.
      match goal with H : Zlength l1 = n1 |- _ => rewrite H in Hnz; exact Hnz end.
Qed.

(* === partial_solve_wit_1_pure === *)
Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process. split_pures; dump_pre_spatial; try assumption; try lia.
  - intros k Hk. match goal with H : no_zero l0, H' : Zlength l0 = n0 |- _ => exact (no_zero_forall l0 n0 H H' k Hk) end.
  - match goal with H : no_zero l0, H' : Zlength l0 = n0 |- _ => exact (no_zero_boundary l0 n0 H H') end.
Qed.

(* === partial_solve_wit_2_pure === *)
Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process. split_pures; dump_pre_spatial; try assumption; try lia.
  - intros k Hk. match goal with H : no_zero l1, H' : Zlength l1 = n1 |- _ => exact (no_zero_forall l1 n1 H H' k Hk) end.
  - match goal with H : no_zero l1, H' : Zlength l1 = n1 |- _ => exact (no_zero_boundary l1 n1 H H') end.
Qed.

(* === partial_solve_wit_4_pure === *)
Lemma proof_of_p054_same_chars_partial_solve_wit_4_pure : p054_same_chars_partial_solve_wit_4_pure.
Proof.
  pre_process. split_pures; dump_pre_spatial; try assumption; try lia.
  - intros k Hk. match goal with H : no_zero l1, H' : Zlength l1 = n1 |- _ => exact (no_zero_forall l1 n1 H H' k Hk) end.
  - match goal with H : no_zero l1, H' : Zlength l1 = n1 |- _ => exact (no_zero_boundary l1 n1 H H') end.
Qed.

(* === partial_solve_wit_6_pure === *)
Lemma proof_of_p054_same_chars_partial_solve_wit_6_pure : p054_same_chars_partial_solve_wit_6_pure.
Proof.
  pre_process. split_pures; dump_pre_spatial; try assumption; try lia.
  - intros k Hk. match goal with H : no_zero l0, H' : Zlength l0 = n0 |- _ => exact (no_zero_forall l0 n0 H H' k Hk) end.
  - match goal with H : no_zero l0, H' : Zlength l0 = n0 |- _ => exact (no_zero_boundary l0 n0 H H') end.
Qed.
