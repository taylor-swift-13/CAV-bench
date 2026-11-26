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
From SimpleC.EE.CAV.verify_20260623_1533574761_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

(* Helper lemma to compute fruit_final_num1/num2 from prefix values at end of list *)

Lemma fruit_final_num1_from_prefix : forall l n1 n2 c,
  fruit_num1_prefix (Zlength l) l = n1 ->
  fruit_num2_prefix (Zlength l) l = n2 ->
  fruit_cur_prefix (Zlength l) l = c ->
  fruit_final_num1 l =
    (if Z.ltb (if Z.leb 0 c then (if Z.ltb n1 0 then c else n1) else n1) 0
     then 0
     else (if Z.leb 0 c then (if Z.ltb n1 0 then c else n1) else n1)).
Proof.
  intros l n1 n2 c H1 H2 H3.
  unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
  unfold fruit_num1_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a cc.
  reflexivity.
Qed.

Lemma fruit_final_num2_from_prefix : forall l n1 n2 c,
  fruit_num1_prefix (Zlength l) l = n1 ->
  fruit_num2_prefix (Zlength l) l = n2 ->
  fruit_cur_prefix (Zlength l) l = c ->
  fruit_final_num2 l =
    (if Z.ltb (if Z.leb 0 c then (if Z.ltb n1 0 then n2 else (if Z.ltb n2 0 then c else n2)) else n2) 0
     then 0
     else (if Z.leb 0 c then (if Z.ltb n1 0 then n2 else (if Z.ltb n2 0 then c else n2)) else n2)).
Proof.
  intros l n1 n2 c H1 H2 H3.
  unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
  unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a b cc.
  reflexivity.
Qed.

Lemma fruit_final_num1_pos : forall l num1 num2 cur,
  num1 = fruit_num1_prefix (Zlength l) l ->
  num2 = fruit_num2_prefix (Zlength l) l ->
  cur = fruit_cur_prefix (Zlength l) l ->
  0 <= num1 ->
  fruit_final_num1 l = num1.
Proof.
  intros l num1 num2 cur Hn1 Hn2 Hc Hp.
  unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
  unfold fruit_num1_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a.
  destruct (Z.leb_spec 0 cc).
  - destruct (Z.ltb_spec num1 0); [lia|].
    destruct (Z.ltb_spec num1 0); [lia|]. reflexivity.
  - destruct (Z.ltb_spec num1 0); [lia|]. reflexivity.
Qed.

Lemma fruit_final_num1_neg_cur_pos : forall l num1 num2 cur,
  num1 = fruit_num1_prefix (Zlength l) l ->
  num2 = fruit_num2_prefix (Zlength l) l ->
  cur = fruit_cur_prefix (Zlength l) l ->
  num1 < 0 ->
  0 <= cur ->
  fruit_final_num1 l = cur.
Proof.
  intros l num1 num2 cur Hn1 Hn2 Hc Hp Hcp.
  unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
  unfold fruit_num1_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a cc.
  destruct (Z.leb_spec 0 cur); [|lia].
  destruct (Z.ltb_spec num1 0); [|lia].
  destruct (Z.ltb_spec cur 0); [lia|]. reflexivity.
Qed.

Lemma fruit_final_num1_neg_cur_neg : forall l num1 num2 cur,
  num1 = fruit_num1_prefix (Zlength l) l ->
  num2 = fruit_num2_prefix (Zlength l) l ->
  cur = fruit_cur_prefix (Zlength l) l ->
  num1 < 0 ->
  cur < 0 ->
  fruit_final_num1 l = 0.
Proof.
  intros l num1 num2 cur Hn1 Hn2 Hc Hp Hcp.
  unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
  unfold fruit_num1_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a cc.
  destruct (Z.leb_spec 0 cur); [lia|].
  destruct (Z.ltb_spec num1 0); [|lia]. reflexivity.
Qed.

Lemma fruit_final_num2_pos_pos : forall l num1 num2 cur,
  num1 = fruit_num1_prefix (Zlength l) l ->
  num2 = fruit_num2_prefix (Zlength l) l ->
  cur = fruit_cur_prefix (Zlength l) l ->
  0 <= num1 ->
  0 <= num2 ->
  fruit_final_num2 l = num2.
Proof.
  intros l num1 num2 cur Hn1 Hn2 Hc Hp1 Hp2.
  unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
  unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a b.
  destruct (Z.leb_spec 0 cc).
  - destruct (Z.ltb_spec num1 0); [lia|].
    destruct (Z.ltb_spec num2 0); [lia|].
    destruct (Z.ltb_spec num2 0); [lia|]. reflexivity.
  - destruct (Z.ltb_spec num2 0); [lia|]. reflexivity.
Qed.

Lemma fruit_final_num2_neg_cur_pos : forall l num1 num2 cur,
  num1 = fruit_num1_prefix (Zlength l) l ->
  num2 = fruit_num2_prefix (Zlength l) l ->
  cur = fruit_cur_prefix (Zlength l) l ->
  num1 < 0 ->
  0 <= cur ->
  0 <= num2 ->
  fruit_final_num2 l = num2.
Proof.
  intros l num1 num2 cur Hn1 Hn2 Hc Hp Hcp Hp2.
  unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
  unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a b cc.
  destruct (Z.leb_spec 0 cur); [|lia].
  destruct (Z.ltb_spec num1 0); [|lia].
  destruct (Z.ltb_spec num2 0); [lia|]. reflexivity.
Qed.

Lemma fruit_final_num2_neg_cur_pos_neg : forall l num1 num2 cur,
  num1 = fruit_num1_prefix (Zlength l) l ->
  num2 = fruit_num2_prefix (Zlength l) l ->
  cur = fruit_cur_prefix (Zlength l) l ->
  num1 < 0 ->
  0 <= cur ->
  num2 < 0 ->
  fruit_final_num2 l = 0.
Proof.
  intros l num1 num2 cur Hn1 Hn2 Hc Hp Hcp Hp2.
  unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
  unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a b cc.
  destruct (Z.leb_spec 0 cur); [|lia].
  destruct (Z.ltb_spec num1 0); [|lia].
  destruct (Z.ltb_spec num2 0); [|lia]. reflexivity.
Qed.

Lemma fruit_final_num2_pos_num1_neg_cur_pos : forall l num1 num2 cur,
  num1 = fruit_num1_prefix (Zlength l) l ->
  num2 = fruit_num2_prefix (Zlength l) l ->
  cur = fruit_cur_prefix (Zlength l) l ->
  0 <= num1 ->
  num2 < 0 ->
  0 <= cur ->
  fruit_final_num2 l = cur.
Proof.
  intros l num1 num2 cur Hn1 Hn2 Hc Hp Hp2 Hcp.
  unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
  unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a b cc.
  destruct (Z.leb_spec 0 cur); [|lia].
  destruct (Z.ltb_spec num1 0); [lia|].
  destruct (Z.ltb_spec num2 0); [|lia].
  destruct (Z.ltb_spec cur 0); [lia|]. reflexivity.
Qed.

Lemma fruit_final_num1_pos_cur_neg : forall l num1 num2 cur,
  num1 = fruit_num1_prefix (Zlength l) l ->
  num2 = fruit_num2_prefix (Zlength l) l ->
  cur = fruit_cur_prefix (Zlength l) l ->
  0 <= num1 ->
  cur < 0 ->
  fruit_final_num1 l = num1.
Proof.
  intros l num1 num2 cur Hn1 Hn2 Hc Hp Hcp.
  unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
  unfold fruit_num1_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a cc.
  destruct (Z.leb_spec 0 cur); [lia|].
  destruct (Z.ltb_spec num1 0); [lia|]. reflexivity.
Qed.

Lemma fruit_final_num2_pos_pos_cur_neg : forall l num1 num2 cur,
  num1 = fruit_num1_prefix (Zlength l) l ->
  num2 = fruit_num2_prefix (Zlength l) l ->
  cur = fruit_cur_prefix (Zlength l) l ->
  0 <= num1 ->
  0 <= num2 ->
  cur < 0 ->
  fruit_final_num2 l = num2.
Proof.
  intros l num1 num2 cur Hn1 Hn2 Hc Hp Hp2 Hcp.
  unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
  unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in *.
  destruct (fruit_state_after_nat (Z.to_nat (Zlength l)) l) as [[a b] cc].
  simpl in *.
  subst a b cc.
  destruct (Z.leb_spec 0 cur); [lia|].
  destruct (Z.ltb_spec num2 0); [lia|]. reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_12 : p067_fruit_distribution_safety_wit_12.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
  match goal with
  | Hsafe : fruit_state_safe l |- _ =>
      destruct Hsafe as [_ Hupd];
      specialize (Hupd i);
      assert (Hbnd : 0 <= i < Zlength l) by lia;
      assert (Hzap : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia);
      rewrite Hzap in *;
      assert (Hd : is_digit (Znth i l 0)) by (unfold is_digit; lia);
      apply Hupd in Hbnd; apply Hbnd in Hd;
      match goal with
      | Hcur : cur = fruit_cur_prefix i l |- _ =>
          rewrite <- Hcur in Hd
      end;
      unfold int_cur_mul10_bound in Hd;
      destruct Hd as [Hd | Hd]; lia
  end.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_14 : p067_fruit_distribution_safety_wit_14.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
  match goal with
  | Hsafe : fruit_state_safe l |- _ =>
      destruct Hsafe as [_ Hupd];
      specialize (Hupd i);
      assert (Hbnd : 0 <= i < Zlength l) by lia;
      assert (Hzap : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia);
      rewrite Hzap in *;
      assert (Hd : is_digit (Znth i l 0)) by (unfold is_digit; lia);
      apply Hupd in Hbnd; apply Hbnd in Hd;
      match goal with
      | Hcur : cur = fruit_cur_prefix i l |- _ =>
          rewrite <- Hcur in Hd
      end;
      unfold int_cur_mul10_bound in Hd;
      destruct Hd as [Hd | Hd]; lia
  end.
Qed.

(* For the 74-77 wits, at end of loop i = len, so prefix at i equals prefix at Zlength l *)
Lemma proof_of_p067_fruit_distribution_safety_wit_74 : p067_fruit_distribution_safety_wit_74.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - (* show total_pre - cur - num2 <= INT_MAX *)
    match goal with
    | Hsafe : fruit_output_safe l total_pre |- _ =>
        destruct Hsafe as [Hsfn1 Hsout]
    end.
    unfold fruit_output in *.
    match goal with
    | Hn1 : _ = fruit_num1_prefix _ _ |- _ =>
        match type of Hn1 with
        | _ = fruit_num1_prefix ?ix _ =>
            assert (Hi_eq : ix = Zlength l) by lia
        end
    end.
    repeat match goal with
    | H : _ = fruit_num1_prefix _ _ |- _ => rewrite Hi_eq in H
    | H : _ = fruit_num2_prefix _ _ |- _ => rewrite Hi_eq in H
    | H : _ = fruit_cur_prefix _ _ |- _ => rewrite Hi_eq in H
    end.
    match goal with
    | Hn1 : ?n1 = fruit_num1_prefix (Zlength l) l,
      Hn2 : ?n2 = fruit_num2_prefix (Zlength l) l,
      Hc  : ?c = fruit_cur_prefix (Zlength l) l |- _ =>
        rewrite (fruit_final_num1_from_prefix l n1 n2 c (eq_sym Hn1) (eq_sym Hn2) (eq_sym Hc)) in Hsfn1, Hsout;
        rewrite (fruit_final_num2_from_prefix l n1 n2 c (eq_sym Hn1) (eq_sym Hn2) (eq_sym Hc)) in Hsout
    end.
    destruct (Z.leb_spec 0 cur); [|lia].
    destruct (Z.ltb_spec num1 0); [|lia].
    destruct (Z.ltb_spec cur 0); [lia|].
    destruct (Z.ltb_spec num2 0); unfold int_min, int_max in *; lia.
  - match goal with
    | Hsafe : fruit_output_safe l total_pre |- _ =>
        destruct Hsafe as [Hsfn1 Hsout]
    end.
    unfold fruit_output in *.
    match goal with
    | Hn1 : _ = fruit_num1_prefix _ _ |- _ =>
        match type of Hn1 with
        | _ = fruit_num1_prefix ?ix _ =>
            assert (Hi_eq : ix = Zlength l) by lia
        end
    end.
    repeat match goal with
    | H : _ = fruit_num1_prefix _ _ |- _ => rewrite Hi_eq in H
    | H : _ = fruit_num2_prefix _ _ |- _ => rewrite Hi_eq in H
    | H : _ = fruit_cur_prefix _ _ |- _ => rewrite Hi_eq in H
    end.
    match goal with
    | Hn1 : ?n1 = fruit_num1_prefix (Zlength l) l,
      Hn2 : ?n2 = fruit_num2_prefix (Zlength l) l,
      Hc  : ?c = fruit_cur_prefix (Zlength l) l |- _ =>
        rewrite (fruit_final_num1_from_prefix l n1 n2 c (eq_sym Hn1) (eq_sym Hn2) (eq_sym Hc)) in Hsfn1, Hsout;
        rewrite (fruit_final_num2_from_prefix l n1 n2 c (eq_sym Hn1) (eq_sym Hn2) (eq_sym Hc)) in Hsout
    end.
    destruct (Z.leb_spec 0 cur); [|lia].
    destruct (Z.ltb_spec num1 0); [|lia].
    destruct (Z.ltb_spec cur 0); [lia|].
    destruct (Z.ltb_spec num2 0); unfold int_min, int_max in *; lia.
Qed.


Lemma proof_of_p067_fruit_distribution_safety_wit_75 : p067_fruit_distribution_safety_wit_75.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - match goal with
    | Hsafe : fruit_output_safe l total_pre |- _ =>
        destruct Hsafe as [Hsfn1 Hsout]
    end.
    unfold fruit_output in *.
    match goal with
    | Hn1 : _ = fruit_num1_prefix _ _ |- _ =>
        match type of Hn1 with
        | _ = fruit_num1_prefix ?ix _ =>
            assert (Hi_eq : ix = Zlength l) by lia
        end
    end.
    repeat match goal with
    | H : _ = fruit_num1_prefix _ _ |- _ => rewrite Hi_eq in H
    | H : _ = fruit_num2_prefix _ _ |- _ => rewrite Hi_eq in H
    | H : _ = fruit_cur_prefix _ _ |- _ => rewrite Hi_eq in H
    end.
    match goal with
    | Hn1 : ?n1 = fruit_num1_prefix (Zlength l) l,
      Hn2 : ?n2 = fruit_num2_prefix (Zlength l) l,
      Hc  : ?c = fruit_cur_prefix (Zlength l) l |- _ =>
        rewrite (fruit_final_num1_from_prefix l n1 n2 c (eq_sym Hn1) (eq_sym Hn2) (eq_sym Hc)) in Hsfn1, Hsout;
        rewrite (fruit_final_num2_from_prefix l n1 n2 c (eq_sym Hn1) (eq_sym Hn2) (eq_sym Hc)) in Hsout
    end.
    destruct (Z.leb_spec 0 cur); [|lia].
    destruct (Z.ltb_spec num1 0); [lia|].
    destruct (Z.ltb_spec num2 0); [|lia].
    destruct (Z.ltb_spec cur 0); [lia|].
    destruct (Z.ltb_spec num1 0); [lia|].
    unfold int_min, int_max in *. lia.
  - match goal with
    | Hsafe : fruit_output_safe l total_pre |- _ =>
        destruct Hsafe as [Hsfn1 Hsout]
    end.
    unfold fruit_output in *.
    match goal with
    | Hn1 : _ = fruit_num1_prefix _ _ |- _ =>
        match type of Hn1 with
        | _ = fruit_num1_prefix ?ix _ =>
            assert (Hi_eq : ix = Zlength l) by lia
        end
    end.
    repeat match goal with
    | H : _ = fruit_num1_prefix _ _ |- _ => rewrite Hi_eq in H
    | H : _ = fruit_num2_prefix _ _ |- _ => rewrite Hi_eq in H
    | H : _ = fruit_cur_prefix _ _ |- _ => rewrite Hi_eq in H
    end.
    match goal with
    | Hn1 : ?n1 = fruit_num1_prefix (Zlength l) l,
      Hn2 : ?n2 = fruit_num2_prefix (Zlength l) l,
      Hc  : ?c = fruit_cur_prefix (Zlength l) l |- _ =>
        rewrite (fruit_final_num1_from_prefix l n1 n2 c (eq_sym Hn1) (eq_sym Hn2) (eq_sym Hc)) in Hsfn1, Hsout;
        rewrite (fruit_final_num2_from_prefix l n1 n2 c (eq_sym Hn1) (eq_sym Hn2) (eq_sym Hc)) in Hsout
    end.
    destruct (Z.leb_spec 0 cur); [|lia].
    destruct (Z.ltb_spec num1 0); [lia|].
    destruct (Z.ltb_spec num2 0); [|lia].
    destruct (Z.ltb_spec cur 0); [lia|].
    destruct (Z.ltb_spec num1 0); [lia|].
    unfold int_min, int_max in *. lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_76 : p067_fruit_distribution_safety_wit_76.
Proof.
  pre_process.
  assert (Hi_eq : i = Zlength l) by lia.
  assert (Hp1 : fruit_num1_prefix (Zlength l) l = num1).
  { rewrite <- Hi_eq. lia. }
  assert (Hp2 : fruit_num2_prefix (Zlength l) l = num2).
  { rewrite <- Hi_eq. lia. }
  assert (Hpc : fruit_cur_prefix (Zlength l) l = cur).
  { rewrite <- Hi_eq. lia. }
  assert (Hpos1 : 0 <= num1) by lia.
  assert (Hpos2 : 0 <= num2) by lia.
  assert (Hf1 : fruit_final_num1 l = num1).
  { apply (fruit_final_num1_pos l num1 num2 cur (eq_sym Hp1) (eq_sym Hp2) (eq_sym Hpc) Hpos1). }
  assert (Hf2 : fruit_final_num2 l = num2).
  { apply (fruit_final_num2_pos_pos l num1 num2 cur (eq_sym Hp1) (eq_sym Hp2) (eq_sym Hpc) Hpos1 Hpos2). }
  match goal with
  | H : fruit_output_safe l total_pre |- _ => destruct H as [_ Hout]
  end.
  unfold fruit_output in Hout. rewrite Hf1, Hf2 in Hout.
  unfold int_min, int_max in *.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_77 : p067_fruit_distribution_safety_wit_77.
Proof.
  pre_process.
  assert (Hi_eq : i = Zlength l) by lia.
  assert (Hp1 : fruit_num1_prefix (Zlength l) l = num1).
  { rewrite <- Hi_eq. lia. }
  assert (Hp2 : fruit_num2_prefix (Zlength l) l = num2).
  { rewrite <- Hi_eq. lia. }
  assert (Hpc : fruit_cur_prefix (Zlength l) l = cur).
  { rewrite <- Hi_eq. lia. }
  assert (Hpos1 : 0 <= num1) by lia.
  assert (Hpos2 : 0 <= num2) by lia.
  assert (Hcn : cur < 0) by lia.
  assert (Hf1 : fruit_final_num1 l = num1).
  { apply (fruit_final_num1_pos_cur_neg l num1 num2 cur (eq_sym Hp1) (eq_sym Hp2) (eq_sym Hpc) Hpos1 Hcn). }
  assert (Hf2 : fruit_final_num2 l = num2).
  { apply (fruit_final_num2_pos_pos_cur_neg l num1 num2 cur (eq_sym Hp1) (eq_sym Hp2) (eq_sym Hpc) Hpos1 Hpos2 Hcn). }
  match goal with
  | H : fruit_output_safe l total_pre |- _ => destruct H as [_ Hout]
  end.
  unfold fruit_output in Hout. rewrite Hf1, Hf2 in Hout.
  unfold int_min, int_max in *.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_1 : p067_fruit_distribution_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_1 : p067_fruit_distribution_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_2 : p067_fruit_distribution_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_3 : p067_fruit_distribution_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_4 : p067_fruit_distribution_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_5 : p067_fruit_distribution_entail_wit_2_5.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_6 : p067_fruit_distribution_entail_wit_2_6.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_7 : p067_fruit_distribution_entail_wit_2_7.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_8 : p067_fruit_distribution_entail_wit_2_8.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_9 : p067_fruit_distribution_entail_wit_2_9.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_10 : p067_fruit_distribution_entail_wit_2_10.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_1 : p067_fruit_distribution_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_2 : p067_fruit_distribution_return_wit_2.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_3 : p067_fruit_distribution_return_wit_3.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_4 : p067_fruit_distribution_return_wit_4.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_5 : p067_fruit_distribution_return_wit_5.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_6 : p067_fruit_distribution_return_wit_6.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_7 : p067_fruit_distribution_return_wit_7.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_8 : p067_fruit_distribution_return_wit_8.
Proof. Admitted. 

