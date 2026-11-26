Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.micromega.Lia.
Require Import Coq.ZArith.Znat.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.Arith.Compare_dec.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260623_19065428271_p072_will_it_fly Require Import p072_will_it_fly_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import ListNotations.
Lemma nth_rev_helper : forall (A: Type) (l: list A) (n: nat) (d: A),
  (n < length l)%nat -> nth n (rev l) d = nth ((length l - 1 - n)%nat) l d.
Proof.
  intros A l. induction l as [|a l IH]; intros n d Hn.
  - simpl in Hn. lia.
  - simpl in Hn.
    assert (Hrc : rev (a :: l) = rev l ++ [a]) by (simpl; reflexivity).
    rewrite Hrc.
    destruct (le_gt_dec (length l) n) as [Hge | Hlt].
    + assert (Heq : n = length l) by lia. subst n.
      assert (Hside : (length l >= length (rev l))%nat) by (rewrite length_rev; lia).
      rewrite app_nth2 with (l := rev l) (l' := [a]) (n := length l) (d := d).
      * rewrite length_rev. rewrite Nat.sub_diag.
        replace ((length (a :: l) - 1 - length l)%nat) with 0%nat by (simpl; lia).
        simpl. reflexivity.
      * exact Hside.
    + assert (Hside : (n < length (rev l))%nat) by (rewrite length_rev; lia).
      rewrite app_nth1 with (l := rev l) (l' := [a]) (n := n) (d := d).
      * rewrite IH by lia.
        replace ((length (a :: l) - 1 - n)%nat) with (S (length l - 1 - n)%nat)%nat.
        ** simpl. reflexivity.
        ** simpl. lia.
      * exact Hside.
Qed.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p072_will_it_fly.
Local Open Scope sac.

(* ===== Helper lemmas (genuinely proved, no Admitted/Axiom) ===== *)

Lemma pal_rev : forall (lv: list Z),
  (forall k, 0 <= k < Zlength lv -> Znth k lv 0 = Znth (Zlength lv - 1 - k) lv 0) ->
  lv = rev lv.
Proof.
  intros lv Hpal.
  apply (proj2 (list_eq_ext lv (rev lv) 0)).
  split.
  - rewrite !Zlength_correct. rewrite !length_rev. reflexivity.
  - intros idx Hidx.
    assert (Hrevnth : Znth idx (rev lv) 0 = Znth (Zlength lv - 1 - idx) lv 0).
    { unfold Znth. rewrite Zlength_correct in Hidx.
      assert (Hlt : (Z.to_nat idx < length lv)%nat) by lia.
      rewrite (nth_rev_helper Z lv (Z.to_nat idx) 0) by exact Hlt.
      rewrite Zlength_correct. f_equal. lia. }
    rewrite Hrevnth. apply Hpal. exact Hidx.
Qed.

Lemma pal_rev_neg : forall (lv: list Z) (i: Z),
  0 <= i < Zlength lv ->
  Znth i lv 0 <> Znth (Zlength lv - 1 - i) lv 0 ->
  lv <> rev lv.
Proof.
  intros lv i Hi Hne Hrev.
  assert (Hrevnth : Znth i (rev lv) 0 = Znth (Zlength lv - 1 - i) lv 0).
  { unfold Znth. rewrite Zlength_correct in Hi.
    assert (Hlt : (Z.to_nat i < length lv)%nat) by lia.
    rewrite (nth_rev_helper Z lv (Z.to_nat i) 0) by exact Hlt.
    rewrite Zlength_correct. f_equal. lia. }
  rewrite <- Hrev in Hrevnth.
  apply Hne. exact Hrevnth.
Qed.

Lemma sum_fold_left_eq : forall (l: list Z), sum l = fold_left (fun acc x => acc + x) l 0.
Proof.
  assert (Hfl : forall l z, fold_left (fun acc x => acc + x) l z = z + sum l).
  { induction l; simpl; intros; [lia | rewrite IHl; lia]. }
  intros l. rewrite Hfl. lia.
Qed.

(* ===== Witness proofs ===== *)

Lemma proof_of_p072_will_it_fly_safety_wit_7 : p072_will_it_fly_safety_wit_7.
Proof.
  pre_process.
  assert (Hsum : s + Znth i lv 0 = sum (sublist 0 (i + 1) lv)).
  { match goal with H : s = sum (sublist 0 i lv) |- _ => rewrite H end.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i lv) by lia.
    unfold sum. simpl. lia. }
  assert (Hrange : INT_MIN <= sum (sublist 0 (i + 1) lv) <= INT_MAX).
  { match goal with H : will_it_fly_int_range lv |- _ => apply (H (i + 1)) end.
    match goal with H : q_size_pre = Zlength lv |- _ => lia end. }
  split_pures.
  - dump_pre_spatial. rewrite Hsum. lia.
  - dump_pre_spatial. rewrite Hsum. lia.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_1 : p072_will_it_fly_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_2 : p072_will_it_fly_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - split_pures; dump_pre_spatial; first
    [ assumption
    | lia
    | (match goal with H : s = sum (sublist 0 i lv) |- _ =>
        rewrite H; rewrite (sublist_split 0 (i + 1) i lv) by lia;
        rewrite sum_app; rewrite (sublist_single 0 i lv) by lia;
        unfold sum; simpl; lia end)
    | (intros k [Hk1 Hk2];
       destruct (Z_lt_le_dec k i) as [Hklt | Hkge];
       [ match goal with H : forall k0, _ -> Znth k0 lv 0 = _ |- _ =>
           apply (H k); split; [exact Hk1 | exact Hklt] end
       | assert (Hki : k = i) by lia; subst k;
         assert (Heq : Zlength lv - 1 - i = q_size_pre - 1 - i)
           by (match goal with H : q_size_pre = Zlength lv |- _ => lia end);
         rewrite Heq;
         match goal with H : Znth i lv 0 = Znth (q_size_pre - 1 - i) lv 0 |- _ => exact H end ]) ].
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_1 : p072_will_it_fly_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + right. reflexivity.
    + split.
      * intros _. split.
        -- assert (Hfull : i = Zlength lv) by lia.
           apply (pal_rev lv).
           intros k Hk.
           match goal with H : forall k0, _ -> Znth k0 lv 0 = _ |- _ => apply (H k) end.
           split; lia.
        -- assert (Hfull : i = Zlength lv) by lia.
           assert (Hs : s = fold_left (fun acc x => acc + x) lv 0).
           { match goal with H : s = sum (sublist 0 i lv) |- _ => rewrite H end.
             rewrite Hfull.
             rewrite (sublist_self lv (Zlength lv)) by lia.
             apply sum_fold_left_eq. }
           lia.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_2 : p072_will_it_fly_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + left. reflexivity.
    + split.
      * intro Hfalse. discriminate Hfalse.
      * intros [Hrev Hfl].
        assert (Hfull : i = Zlength lv) by lia.
        assert (Hs : s = fold_left (fun acc x => acc + x) lv 0).
        { match goal with H : s = sum (sublist 0 i lv) |- _ => rewrite H end.
          rewrite Hfull.
          rewrite (sublist_self lv (Zlength lv)) by lia.
          apply sum_fold_left_eq. }
        lia.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_3 : p072_will_it_fly_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + left. reflexivity.
    + split.
      * intro Hfalse. discriminate Hfalse.
      * intros [Hrev Hfl].
        exfalso.
        assert (Hrange : 0 <= i < Zlength lv) by lia.
        assert (Hmism : Znth i lv 0 <> Znth (Zlength lv - 1 - i) lv 0).
        { match goal with
          | H : Znth i lv 0 <> Znth (q_size_pre - 1 - i) lv 0,
            Heq : q_size_pre = Zlength lv |- _ =>
              rewrite Heq in H; exact H
          end. }
        exact (pal_rev_neg lv i Hrange Hmism Hrev).
Qed.
