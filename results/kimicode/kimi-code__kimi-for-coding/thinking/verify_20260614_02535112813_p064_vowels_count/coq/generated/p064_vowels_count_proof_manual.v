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
From SimpleC.EE.CAV.verify_20260614_02535112813_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

Lemma count_regular_vowels_list_app :
  forall l1 l2,
    count_regular_vowels_list (l1 ++ l2) =
    count_regular_vowels_list l1 + count_regular_vowels_list l2.
Proof.
  induction l1; intros; simpl; try reflexivity; try lia.
  rewrite IHl1.
  destruct (is_regular_vowel a); lia.
Qed.

Lemma count_regular_vowels_list_nonneg :
  forall (l : list Z), 0 <= count_regular_vowels_list l.
Proof.
  induction l; simpl; try lia.
  destruct (is_regular_vowel a); lia.
Qed.

Lemma count_regular_vowels_list_bound :
  forall (l : list Z), count_regular_vowels_list l <= Z.of_nat (List.length l).
Proof.
  induction l; simpl; try lia.
  destruct (is_regular_vowel a); lia.
Qed.

Lemma firstn_S_nth :
  forall (n : nat) (l : list Z) (d : Z),
    (n < List.length l)%nat ->
    firstn (S n) l = firstn n l ++ nth n l d :: nil.
Proof.
  induction n; intros l d Hn; destruct l; simpl in *; try lia; auto.
  rewrite (IHn l d) by lia. reflexivity.
Qed.

Lemma count_regular_vowels_upto_0 :
  forall (l : list Z), count_regular_vowels_upto 0 l = 0.
Proof.
  intros l. unfold count_regular_vowels_upto. simpl. reflexivity.
Qed.

Lemma count_regular_vowels_upto_S :
  forall (i : Z) (l : list Z),
    0 <= i < Zlength l ->
    count_regular_vowels_upto (i + 1) l =
    count_regular_vowels_upto i l + (if is_regular_vowel (Znth i l 0) then 1 else 0).
Proof.
  intros i l Hi.
  unfold count_regular_vowels_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  assert (Hn : (Z.to_nat i < List.length l)%nat).
  { rewrite Zlength_correct in Hi. lia. }
  rewrite firstn_S_nth with (d := 0) by auto.
  rewrite count_regular_vowels_list_app.
  simpl.
  unfold Znth. lia.
Qed.

Lemma count_regular_vowels_upto_nonneg :
  forall (i : Z) (l : list Z), 0 <= i -> 0 <= count_regular_vowels_upto i l.
Proof.
  intros i l Hi.
  unfold count_regular_vowels_upto.
  apply count_regular_vowels_list_nonneg.
Qed.

Lemma Zto_nat_Zlength :
  forall (l : list Z), Z.to_nat (Zlength l) = List.length l.
Proof.
  induction l; simpl; auto.
  rewrite Zlength_correct. simpl. lia.
Qed.

Lemma count_regular_vowels_upto_bound :
  forall (i : Z) (l : list Z), 0 <= i <= Zlength l -> count_regular_vowels_upto i l <= i.
Proof.
  intros i l Hi.
  unfold count_regular_vowels_upto.
  transitivity (Z.of_nat (List.length (firstn (Z.to_nat i) l))).
  - apply count_regular_vowels_list_bound.
  - rewrite firstn_length_le by (rewrite Zlength_correct in Hi; lia).
    rewrite Zlength_correct in Hi. lia.
Qed.

Lemma count_regular_vowels_upto_len :
  forall (l : list Z), count_regular_vowels_upto (Zlength l) l = count_regular_vowels_list l.
Proof.
  intros l. unfold count_regular_vowels_upto.
  rewrite Zto_nat_Zlength. rewrite firstn_all. reflexivity.
Qed.

Lemma Znth_app_l :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    Znth i (l ++ 0 :: nil) 0 = Znth i l 0.
Proof.
  intros l i Hi.
  rewrite app_Znth1; try auto; try lia.
Qed.

Lemma Zlength_eq_0_nil :
  forall (l : list Z), Zlength l = 0 -> l = nil.
Proof.
  intros l Hl.
  rewrite Zlength_correct in Hl.
  destruct l; auto.
  simpl in Hl. lia.
Qed.

Lemma is_regular_vowel_false :
  forall x,
    x <> 97 -> x <> 101 -> x <> 105 -> x <> 111 -> x <> 117 ->
    x <> 65 -> x <> 69 -> x <> 73 -> x <> 79 -> x <> 85 ->
    is_regular_vowel x = false.
Proof.
  intros x H97 H101 H105 H111 H117 H65 H69 H73 H79 H85.
  unfold is_regular_vowel.
  assert (H1 : (x =? 97)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (H2 : (x =? 101)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (H3 : (x =? 105)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (H4 : (x =? 111)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (H5 : (x =? 117)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (H6 : (x =? 65)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (H7 : (x =? 69)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (H8 : (x =? 73)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (H9 : (x =? 79)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (H10 : (x =? 85)%Z = false) by (apply Z.eqb_neq; assumption).
  rewrite H1, H2, H3, H4, H5, H6, H7, H8, H9, H10.
  reflexivity.
Qed.

Lemma is_regular_vowel_false_alt :
  forall x,
    x <> 85 -> x <> 79 -> x <> 73 -> x <> 69 -> x <> 65 ->
    x <> 117 -> x <> 111 -> x <> 105 -> x <> 101 -> x <> 97 ->
    is_regular_vowel x = false.
Proof.
  intros. apply is_regular_vowel_false; auto.
Qed.

Lemma last_y_add_empty :
  last_y_add nil = 0.
Proof. reflexivity. Qed.

Lemma last_y_add_y :
  forall (l : list Z),
    0 < Zlength l ->
    (Znth (Zlength l - 1) l 0 = 121 \/ Znth (Zlength l - 1) l 0 = 89) ->
    last_y_add l = 1.
Proof.
  intros l Hn Hlast.
  unfold last_y_add.
  destruct (Z.eqb_spec (Zlength l) 0); [lia|].
  destruct Hlast as [Hly | HUY].
  - rewrite Hly. unfold is_y. rewrite Z.eqb_refl. reflexivity.
  - rewrite HUY. unfold is_y. rewrite Z.eqb_refl. simpl. reflexivity.
Qed.

Lemma last_y_add_not_y :
  forall (l : list Z),
    0 < Zlength l ->
    Znth (Zlength l - 1) l 0 <> 121 ->
    Znth (Zlength l - 1) l 0 <> 89 ->
    last_y_add l = 0.
Proof.
  intros l Hn H1 H2.
  unfold last_y_add.
  destruct (Z.eqb_spec (Zlength l) 0); [lia|].
  unfold is_y.
  assert (Hb1 : (Znth (Zlength l - 1) l 0 =? 121)%Z = false) by (apply Z.eqb_neq; assumption).
  assert (Hb2 : (Znth (Zlength l - 1) l 0 =? 89)%Z = false) by (apply Z.eqb_neq; assumption).
  rewrite Hb1, Hb2.
  reflexivity.
Qed.

Ltac solve_safety :=
  pre_process;
  match goal with
  | H : ?c = count_regular_vowels_upto ?i ?l |- _ =>
      assert (Hcount_bound : 0 <= c <= i)
        by (rewrite H; split;
            [ apply count_regular_vowels_upto_nonneg; lia
            | apply count_regular_vowels_upto_bound; lia ])
  end;
  split_pures;
  (dump_pre_spatial; try lia; try assumption).

Ltac solve_partial :=
  pre_process;
  match goal with
  | |- context [CharArray.full ?p ?n ?lst] =>
      match goal with
      | |- context [CharArray.missing_i ?p ?idx 0 ?n2 ?lst2] =>
          sep_apply_l_atomic (CharArray.full_split_to_missing_i p idx n lst 0)
      end
  end;
  [ split_pures; dump_pre_spatial; try lia; try assumption
  | split_pure_spatial;
    [ cancel
    | split_pures; dump_pre_spatial; try assumption; try lia ] ].

Lemma proof_of_p064_vowels_count_safety_wit_13 : p064_vowels_count_safety_wit_13.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_15 : p064_vowels_count_safety_wit_15.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_17 : p064_vowels_count_safety_wit_17.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_19 : p064_vowels_count_safety_wit_19.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_21 : p064_vowels_count_safety_wit_21.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_23 : p064_vowels_count_safety_wit_23.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_25 : p064_vowels_count_safety_wit_25.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_27 : p064_vowels_count_safety_wit_27.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_29 : p064_vowels_count_safety_wit_29.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_31 : p064_vowels_count_safety_wit_31.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_51 : p064_vowels_count_safety_wit_51.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_53 : p064_vowels_count_safety_wit_53.
Proof. solve_safety. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process.
  rewrite H in *.
  split_pure_spatial;
  [ cancel
  | split_pures;
    (dump_pre_spatial;
     try rewrite count_regular_vowels_upto_0;
     try reflexivity;
     try lia;
     try assumption) ].
Qed.

Ltac solve_entail_vowel :=
  pre_process;
  match goal with
  | Hlen : Zlength ?l = ?len |- _ =>
      rewrite Hlen in *;
      rewrite Znth_app_l in * by lia
  end;
  split_pure_spatial;
  [ cancel
  | split_pures;
    dump_pre_spatial;
    try (match goal with
         | Hc : ?c = count_regular_vowels_upto ?i ?l,
           Hv : Znth ?i ?l 0 = _ |- _ =>
             rewrite Hc;
             assert (Hstep : count_regular_vowels_upto (i + 1) l =
               count_regular_vowels_upto i l + (if is_regular_vowel (Znth i l 0) then 1 else 0))
               by (apply count_regular_vowels_upto_S; lia);
             rewrite Hstep;
             rewrite Hv;
             simpl;
             lia
         end);
    try assumption; try lia; try reflexivity ].

Ltac solve_entail_not_vowel :=
  pre_process;
  match goal with
  | Hlen : Zlength ?l = ?len |- _ =>
      rewrite Hlen in *;
      rewrite Znth_app_l in * by lia
  end;
  split_pure_spatial;
  [ cancel
  | split_pures;
    dump_pre_spatial;
    try (match goal with
         | Hc : ?c = count_regular_vowels_upto ?i ?l,
           Hv : Znth ?i ?l 0 <> 85,
           H0 : Znth ?i ?l 0 <> 79,
           H1 : Znth ?i ?l 0 <> 73,
           H2 : Znth ?i ?l 0 <> 69,
           H3 : Znth ?i ?l 0 <> 65,
           H4 : Znth ?i ?l 0 <> 117,
           H5 : Znth ?i ?l 0 <> 111,
           H6 : Znth ?i ?l 0 <> 105,
           H7 : Znth ?i ?l 0 <> 101,
           H8 : Znth ?i ?l 0 <> 97 |- _ =>
             rewrite Hc;
             assert (Hstep : count_regular_vowels_upto (i + 1) l =
               count_regular_vowels_upto i l + (if is_regular_vowel (Znth i l 0) then 1 else 0))
               by (apply count_regular_vowels_upto_S; lia);
             rewrite Hstep;
             assert (Hfalse : is_regular_vowel (Znth i l 0) = false)
               by (apply is_regular_vowel_false_alt; do 10 (try assumption));
             rewrite Hfalse;
             simpl;
             lia
         end);
    try assumption; try lia; try reflexivity ].

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof. solve_entail_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof. solve_entail_not_vowel. Qed.

Ltac solve_return_y :=
  pre_process;
  split_pure_spatial;
  [ cancel
  | split_pures;
    [ assumption
    | match goal with
      | Hc : ?c = count_regular_vowels_upto ?i ?l,
        Hlen : Zlength ?l = ?len,
        Hge : ?i >= ?len,
        Hle : ?i <= ?len,
        Hy : Znth (?len - 1) (?l ++ 0 :: nil) 0 = _ |- _ =>
          assert (Hi : i = len) by lia;
          rewrite Hi in Hc;
          unfold problem_64_spec;
          rewrite Hc;
          rewrite <- Hlen;
          rewrite count_regular_vowels_upto_len;
          assert (Hlast : Znth (Zlength l - 1) l 0 = _)
            by (rewrite <- Hlen; rewrite Znth_app_l; [exact Hy | lia]);
          first [ apply (last_y_add_y _ _ (or_introl Hlast)); lia
                | apply (last_y_add_y _ _ (or_intror Hlast)); lia ]
      end ] ].

Ltac solve_return_not_y :=
  pre_process;
  split_pure_spatial;
  [ cancel
  | split_pures;
    [ assumption
    | match goal with
      | Hc : ?c = count_regular_vowels_upto ?i ?l,
        Hlen : Zlength ?l = ?len,
        Hge : ?i >= ?len,
        Hle : ?i <= ?len,
        H89 : Znth (?len - 1) (?l ++ 0 :: nil) 0 <> 89,
        H121 : Znth (?len - 1) (?l ++ 0 :: nil) 0 <> 121 |- _ =>
          assert (Hi : i = len) by lia;
          rewrite Hi in Hc;
          unfold problem_64_spec;
          rewrite Hc;
          rewrite <- Hlen;
          rewrite count_regular_vowels_upto_len;
          assert (Hlast121 : Znth (Zlength l - 1) l 0 <> 121)
            by (rewrite <- Hlen; rewrite Znth_app_l; [exact H121 | lia]);
          assert (Hlast89 : Znth (Zlength l - 1) l 0 <> 89)
            by (rewrite <- Hlen; rewrite Znth_app_l; [exact H89 | lia]);
          apply (last_y_add_not_y _ _ Hlast121 Hlast89); lia
      end ] ].

Ltac solve_return_empty :=
  pre_process;
  split_pure_spatial;
  [ cancel
  | split_pures;
    [ assumption
    | match goal with
      | Hc : ?c = count_regular_vowels_upto ?i ?l,
        Hlen : Zlength ?l = ?len,
        Hle1 : ?len <= 0,
        Hle2 : ?i <= ?len |- _ =>
          assert (Hi : i = 0) by lia;
          assert (Hl0 : len = 0) by lia;
          rewrite Hi in Hc;
          unfold problem_64_spec;
          rewrite Hc;
          rewrite count_regular_vowels_upto_0;
          assert (Hnil : l = nil) by (apply Zlength_eq_0_nil; lia);
          rewrite Hnil;
          simpl;
          lia
      end ] ].

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof. solve_return_y. Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof. solve_return_y. Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof. solve_return_empty. Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof. solve_return_not_y. Qed.


Lemma proof_of_p064_vowels_count_partial_solve_wit_1_pure : p064_vowels_count_partial_solve_wit_1_pure.
Proof.
  pre_process.
  split_pures;
  (dump_pre_spatial; try cancel; try lia; try assumption; try reflexivity).
Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_1_aux : p064_vowels_count_partial_solve_wit_1_aux.
Proof.
  pre_process.
  split_pures;
  (dump_pre_spatial; try cancel; try lia; try assumption; try reflexivity).
Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_2 : p064_vowels_count_partial_solve_wit_2.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_3 : p064_vowels_count_partial_solve_wit_3.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_4 : p064_vowels_count_partial_solve_wit_4.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_5 : p064_vowels_count_partial_solve_wit_5.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_6 : p064_vowels_count_partial_solve_wit_6.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_7 : p064_vowels_count_partial_solve_wit_7.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_8 : p064_vowels_count_partial_solve_wit_8.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_9 : p064_vowels_count_partial_solve_wit_9.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_10 : p064_vowels_count_partial_solve_wit_10.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_11 : p064_vowels_count_partial_solve_wit_11.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_12 : p064_vowels_count_partial_solve_wit_12.
Proof. solve_partial. Qed.

Lemma proof_of_p064_vowels_count_partial_solve_wit_13 : p064_vowels_count_partial_solve_wit_13.
Proof. solve_partial. Qed.
