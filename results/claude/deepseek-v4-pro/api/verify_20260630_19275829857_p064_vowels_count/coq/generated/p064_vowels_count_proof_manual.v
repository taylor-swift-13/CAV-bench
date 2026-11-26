Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From SimpleC.EE.CAV.verify_20260630_19275829857_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope Z_scope.
Local Open Scope sac.

(* ============================================================ *)
(* Safety witnesses (13, 15, 17, 19, 21, 23, 25, 27, 29, 31)    *)
(* All have: count = count_regular_vowels_upto i l,              *)
(*           0 <= i, i < len, len < INT_MAX                      *)
(* Conclusion: count+1 <= INT_MAX && INT_MIN <= count+1           *)
(* ============================================================ *)

Ltac prove_safety_common :=
  pre_process_default;
  split_pures;
  [ dump_pre_spatial;
    match goal with
    | Hcount : ?count = count_regular_vowels_upto ?i ?l,
      Hi0 : 0 <= ?i,
      Hlenlt : ?len < 2147483647,
      Hilt : ?i < ?len
      |- ?count + 1 <= 2147483647 =>
      assert (count_regular_vowels_upto i l <= i) by
        (clear -Hi0; revert i l Hi0; intros k xs Hk;
         unfold count_regular_vowels_upto;
         induction (firstn (Z.to_nat k) xs) as [|x xs' IH]; simpl; try lia;
         destruct (is_regular_vowel x); lia);
      rewrite Hcount; lia
    end
  | dump_pre_spatial; lia ].

Lemma proof_of_p064_vowels_count_safety_wit_13 : p064_vowels_count_safety_wit_13.
Proof. prove_safety_common. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_15 : p064_vowels_count_safety_wit_15.
Proof. prove_safety_common. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_17 : p064_vowels_count_safety_wit_17.
Proof. prove_safety_common. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_19 : p064_vowels_count_safety_wit_19.
Proof. prove_safety_common. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_21 : p064_vowels_count_safety_wit_21.
Proof. prove_safety_common. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_23 : p064_vowels_count_safety_wit_23.
Proof. prove_safety_common. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_25 : p064_vowels_count_safety_wit_25.
Proof. prove_safety_common. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_27 : p064_vowels_count_safety_wit_27.
Proof. prove_safety_common. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_29 : p064_vowels_count_safety_wit_29.
Proof. prove_safety_common. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_31 : p064_vowels_count_safety_wit_31.
Proof. prove_safety_common. Qed.

(* Safety witnesses 51, 53: i >= len, i <= len => i = len *)
Ltac prove_safety_end :=
  pre_process_default;
  split_pures;
  [ dump_pre_spatial;
    match goal with
    | Hcount : ?count = count_regular_vowels_upto ?i ?l,
      Hige : ?i >= ?len, Hile : ?i <= ?len,
      Hlenlt : ?len < 2147483647
      |- ?count + 1 <= 2147483647 =>
      assert (i = len) by lia; subst i;
      assert (count_regular_vowels_upto len l <= len) by
        (unfold count_regular_vowels_upto;
         induction (firstn (Z.to_nat len) l) as [|x xs' IH]; simpl; try lia;
         destruct (is_regular_vowel x); lia);
      rewrite Hcount; lia
    end
  | dump_pre_spatial; lia ].

Lemma proof_of_p064_vowels_count_safety_wit_51 : p064_vowels_count_safety_wit_51.
Proof. prove_safety_end. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_53 : p064_vowels_count_safety_wit_53.
Proof. prove_safety_end. Qed.

(* ============================================================ *)
(* Entail witness 1 (loop entry)                                 *)
(* ============================================================ *)
Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process_default.
  split_pure_spatial; [| cancel].
  split_pures.
  - lia.
  - lia.
  - unfold count_regular_vowels_upto. reflexivity.
  - auto.
  - lia.
Qed.

(* ============================================================ *)
(* Entail witnesses 2_1 through 2_11 (loop body)                 *)
(* ============================================================ *)

Ltac get_zlen_from_full :=
  match goal with
  | Hfull : CharArray.full ?s (?len + 1) (app ?l (cons 0 nil)) |- _ =>
    prop_apply_p (full_Zlength s (len + 1) (app l (cons 0 nil)));
    [ cancel (CharArray.full s (len + 1) (app l (cons 0 nil)))
    | intro Hzlen ];
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hzlen; simpl in Hzlen;
    assert (Zlength l = len) by lia; clear Hzlen
  end.

Ltac prove_entail_body :=
  pre_process_default;
  get_zlen_from_full;
  split_pure_spatial; [| cancel];
  split_pures;
  [ dump_pre_spatial; lia
  | dump_pre_spatial; lia
  | idtac
  | auto
  | dump_pre_spatial; lia ];
  match goal with
  | Hcount : ?count = count_regular_vowels_upto ?i ?l,
    Hi0 : 0 <= ?i, Hilt : ?i < ?len,
    Hzl : Zlength ?l = ?len
    |- ?count + 1 = count_regular_vowels_upto (?i + 1) ?l =>
    rewrite Hcount;
    unfold count_regular_vowels_upto;
    rewrite Z2Nat.inj_add by lia; rewrite Nat.add_1_r;
    assert (Z.to_nat i < length l)%nat as Hlt_nat
      by (rewrite Zlength_correct in Hzl; lia);
    assert (firstn (S (Z.to_nat i)) l = firstn (Z.to_nat i) l ++ (nth (Z.to_nat i) l 0 :: nil)) as Hfirstn
    by (clear -Hlt_nat; generalize dependent l;
      induction (Z.to_nat i) as [|k IH]; destruct l; simpl; intros; try lia;
      [reflexivity | rewrite IH by lia; reflexivity]);
    rewrite Hfirstn; clear Hfirstn;
    assert (forall xs y, count_regular_vowels_list (xs ++ (y :: nil)) =
      count_regular_vowels_list xs + (if is_regular_vowel y then 1 else 0)) as Happ
    by (induction xs as [|x xs IH]; simpl; intros y;
      [destruct (is_regular_vowel y); lia | rewrite IH; destruct (is_regular_vowel x); lia]);
    rewrite Happ;
    assert (Znth i l 0 = nth (Z.to_nat i) l 0) as Hznth
      by (apply Znth_nth; lia);
    rewrite <- Hznth;
    match goal with
    | Hznth_eq : Znth ?i (app ?l (cons 0 nil)) 0 = ?v |- _ =>
      assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) as Hznth_l
        by (apply Znth_app1; rewrite Zlength_correct in Hzl; lia);
      rewrite Hznth_l in Hznth_eq; rewrite Hznth_eq;
      vm_compute; reflexivity
    end
  | Hcount : ?count = count_regular_vowels_upto ?i ?l,
    Hi0 : 0 <= ?i, Hilt : ?i < ?len,
    Hzl : Zlength ?l = ?len
    |- ?count = count_regular_vowels_upto (?i + 1) ?l =>
    rewrite Hcount;
    unfold count_regular_vowels_upto;
    rewrite Z2Nat.inj_add by lia; rewrite Nat.add_1_r;
    assert (Z.to_nat i < length l)%nat as Hlt_nat
      by (rewrite Zlength_correct in Hzl; lia);
    assert (firstn (S (Z.to_nat i)) l = firstn (Z.to_nat i) l ++ (nth (Z.to_nat i) l 0 :: nil)) as Hfirstn
    by (clear -Hlt_nat; generalize dependent l;
      induction (Z.to_nat i) as [|k IH]; destruct l; simpl; intros; try lia;
      [reflexivity | rewrite IH by lia; reflexivity]);
    rewrite Hfirstn; clear Hfirstn;
    assert (forall xs y, count_regular_vowels_list (xs ++ (y :: nil)) =
      count_regular_vowels_list xs + (if is_regular_vowel y then 1 else 0)) as Happ
    by (induction xs as [|x xs IH]; simpl; intros y;
      [destruct (is_regular_vowel y); lia | rewrite IH; destruct (is_regular_vowel x); lia]);
    rewrite Happ;
    assert (Znth i l 0 = nth (Z.to_nat i) l 0) as Hznth
      by (apply Znth_nth; lia);
    rewrite <- Hznth;
    unfold is_regular_vowel;
    repeat match goal with
    | Hneq : Znth ?i (app ?l (cons 0 nil)) 0 <> ?v |-
      context [Z.eqb (Znth ?i ?l 0) ?v] =>
      destruct (Z.eqb_spec (Znth i l 0) v); [subst; exfalso; apply Hneq;
        assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
          by (apply Znth_app1; rewrite Zlength_correct in Hzl; lia);
        rewrite H0; reflexivity | ]
    end;
    reflexivity
  end.

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof. prove_entail_body. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof. prove_entail_body. Qed.

(* ============================================================ *)
(* Return witnesses (1-4)                                        *)
(* ============================================================ *)
Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process_default.
  get_zlen_from_full.
  split_pure_spatial; [| cancel].
  split_pures; [auto | idtac].
  unfold problem_64_spec.
  match goal with
  | Hcount : ?count = count_regular_vowels_upto ?i ?l,
    Hige : ?i >= ?len, Hile : ?i <= ?len,
    Hzl : Zlength ?l = ?len,
    Hlast : Znth (?len - 1) (app ?l (cons 0 nil)) 0 = 121,
    Hlenpos : ?len > 0
    |- _ =>
    assert (i = len) by lia; subst i;
    unfold count_regular_vowels_upto;
    rewrite Zlength_correct in Hzl;
    assert (Z.to_nat len = length l) as Hnat by lia;
    rewrite Hnat; rewrite firstn_all; rewrite Hcount;
    assert (Znth (len - 1) (app l (cons 0 nil)) 0 = Znth (len - 1) l 0)
      by (apply Znth_app1; lia);
    rewrite H in Hlast;
    assert (last_y_add l = 1)
    by (unfold last_y_add; destruct (Z.eqb_spec (Zlength l) 0); try lia;
      rewrite Hlast; unfold is_y; vm_compute; reflexivity);
    rewrite H0; lia
  end.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process_default.
  get_zlen_from_full.
  split_pure_spatial; [| cancel].
  split_pures; [auto | idtac].
  unfold problem_64_spec.
  match goal with
  | Hcount : ?count = count_regular_vowels_upto ?i ?l,
    Hige : ?i >= ?len, Hile : ?i <= ?len,
    Hzl : Zlength ?l = ?len,
    Hlast : Znth (?len - 1) (app ?l (cons 0 nil)) 0 = 89,
    Hlenpos : ?len > 0
    |- _ =>
    assert (i = len) by lia; subst i;
    unfold count_regular_vowels_upto;
    rewrite Zlength_correct in Hzl;
    assert (Z.to_nat len = length l) as Hnat by lia;
    rewrite Hnat; rewrite firstn_all; rewrite Hcount;
    assert (Znth (len - 1) (app l (cons 0 nil)) 0 = Znth (len - 1) l 0)
      by (apply Znth_app1; lia);
    rewrite H in Hlast;
    assert (last_y_add l = 1)
    by (unfold last_y_add; destruct (Z.eqb_spec (Zlength l) 0); try lia;
      rewrite Hlast; unfold is_y; vm_compute; reflexivity);
    rewrite H0; lia
  end.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof.
  pre_process_default.
  get_zlen_from_full.
  split_pure_spatial; [| cancel].
  split_pures; [auto | idtac].
  unfold problem_64_spec.
  match goal with
  | Hcount : ?count = count_regular_vowels_upto ?i ?l,
    Hige : ?i >= ?len, Hile : ?i <= ?len,
    Hzl : Zlength ?l = ?len,
    Hlenle : ?len <= 0
    |- _ =>
    assert (i = len) by lia; subst i;
    unfold count_regular_vowels_upto;
    rewrite Zlength_correct in Hzl;
    assert (Z.to_nat len = length l) as Hnat by lia;
    rewrite Hnat; rewrite firstn_all; rewrite Hcount;
    assert (last_y_add l = 0)
    by (unfold last_y_add; destruct (Z.eqb_spec (Zlength l) 0); auto; lia);
    rewrite H; lia
  end.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof.
  pre_process_default.
  get_zlen_from_full.
  split_pure_spatial; [| cancel].
  split_pures; [auto | idtac].
  unfold problem_64_spec.
  match goal with
  | Hcount : ?count = count_regular_vowels_upto ?i ?l,
    Hige : ?i >= ?len, Hile : ?i <= ?len,
    Hzl : Zlength ?l = ?len,
    Hlenpos : ?len > 0,
    Hneq121 : Znth (?len - 1) (app ?l (cons 0 nil)) 0 <> 121,
    Hneq89 : Znth (?len - 1) (app ?l (cons 0 nil)) 0 <> 89
    |- _ =>
    assert (i = len) by lia; subst i;
    unfold count_regular_vowels_upto;
    rewrite Zlength_correct in Hzl;
    assert (Z.to_nat len = length l) as Hnat by lia;
    rewrite Hnat; rewrite firstn_all; rewrite Hcount;
    assert (Znth (len - 1) (app l (cons 0 nil)) 0 = Znth (len - 1) l 0)
      by (apply Znth_app1; lia);
    rewrite H in *;
    assert (last_y_add l = 0)
    by (unfold last_y_add; destruct (Z.eqb_spec (Zlength l) 0); try lia;
      unfold is_y;
      destruct (Z.eqb_spec (Znth (len - 1) l 0) 121); [exfalso; auto |];
      destruct (Z.eqb_spec (Znth (len - 1) l 0) 89); [exfalso; auto |];
      reflexivity);
    rewrite H0; lia
  end.
Qed.

(* ============================================================ *)
(* Partial solve witnesses                                       *)
(* ============================================================ *)
Lemma proof_of_p064_vowels_count_partial_solve_wit_1_pure : p064_vowels_count_partial_solve_wit_1_pure.
Proof.
  pre_process_default.
  split_pure_spatial; [| cancel].
  split_pures; auto.
Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_1 : p064_vowels_count_partial_solve_wit_1.
Proof.
  unfold p064_vowels_count_partial_solve_wit_1.
  intro H. apply H.
Qed.

Ltac prove_partial_solve_one :=
  pre_process_default;
  split_pure_spatial; [| idtac];
  split_pures; [auto | auto | auto | auto | auto | auto |];
  sep_apply_l_atomic (char_array_strategy1_correctness i (len + 1) s (app l (cons 0 nil)));
  [ cancel (CharArray.full s (len + 1) (app l (cons 0 nil)))
  | ];
  match goal with
  | |- (CharArray.missing_i ?s ?i 0 (?len + 1) (app ?l (cons 0 nil))) ** _ |-- _ =>
    eapply Ent_R_trans; [apply sep_star_Ent_R_combine |];
    cancel (CharArray.missing_i s i 0 (len + 1) (app l (cons 0 nil)))
  end;
  match goal with
  | |- (ALL v : Z, " v = ?zv " && emp -* _) |-- _ =>
    apply all_Ent_L with (x := zv);
    apply pure_Ent_L_imp; intro; subst;
    apply Ent_R_refl
  end.

Lemma proof_of_p064_vowels_count_partial_solve_wit_2 : p064_vowels_count_partial_solve_wit_2.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_3 : p064_vowels_count_partial_solve_wit_3.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_4 : p064_vowels_count_partial_solve_wit_4.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_5 : p064_vowels_count_partial_solve_wit_5.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_6 : p064_vowels_count_partial_solve_wit_6.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_7 : p064_vowels_count_partial_solve_wit_7.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_8 : p064_vowels_count_partial_solve_wit_8.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_9 : p064_vowels_count_partial_solve_wit_9.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_10 : p064_vowels_count_partial_solve_wit_10.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_11 : p064_vowels_count_partial_solve_wit_11.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_12 : p064_vowels_count_partial_solve_wit_12.
Proof. prove_partial_solve_one. Qed.
Lemma proof_of_p064_vowels_count_partial_solve_wit_13 : p064_vowels_count_partial_solve_wit_13.
Proof. prove_partial_solve_one. Qed.
