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
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From SimpleC.EE.CAV.verify_20260614_04235014027_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list_scope.
Import ListNotations.
Import naive_C_Rules.
Require Import p027_filp_case.
Import string_bridge.
Local Open Scope sac.

(* ---------- Helper lemmas about string_of_list ---------- *)

Lemma string_of_list_length : forall (l : list Z),
  String.length (string_of_list l) = Z.to_nat (Zlength l).
Proof.
  induction l; simpl; auto.
  rewrite Zlength_cons.
  rewrite IHl.
  pose proof (Zlength_nonneg l).
  lia.
Qed.

Lemma string_of_list_get : forall (l : list Z) (i : nat),
  (i < String.length (string_of_list l))%nat ->
  String.get i (string_of_list l) = Some (ascii_of (Znth (Z.of_nat i) l 0)).
Proof.
  induction l; intros.
  - simpl in H. lia.
  - simpl in *.
    destruct i.
    + reflexivity.
    + rewrite Nat2Z.inj_succ.
      rewrite Znth_cons by lia.
      replace (Z.succ (Z.of_nat i) - 1) with (Z.of_nat i) by lia.
      apply IHl. lia.
Qed.

Lemma nat_of_ascii_ascii_of_z : forall z,
  0 <= z <= 127 ->
  nat_of_ascii (ascii_of z) = Z.to_nat z.
Proof.
  intros. unfold ascii_of. rewrite nat_ascii_embedding by lia. reflexivity.
Qed.

Lemma char_range_tail : forall (l : list Z) (a : Z),
  char_range (a :: l) -> char_range l.
Proof.
  intros l a H i Hi.
  assert (Hi' : 0 <= i + 1 < Zlength (a :: l)) by (rewrite Zlength_cons; lia).
  specialize (H (i + 1) Hi').
  rewrite Znth_cons in H by lia.
  replace (i + 1 - 1) with i in H by lia.
  exact H.
Qed.

Lemma string_of_list_get_inv : forall (l : list Z) (i : nat) (c : ascii),
  char_range l ->
  (i < String.length (string_of_list l))%nat ->
  String.get i (string_of_list l) = Some c ->
  Znth (Z.of_nat i) l 0 = Z.of_nat (nat_of_ascii c).
Proof.
  induction l; intros.
  - simpl in H0. lia.
  - simpl in H0. destruct i.
    + simpl in H1. inversion H1; subst.
      assert (Ha : 0 <= a <= 127).
      { specialize (H 0). rewrite Zlength_cons in H. pose proof (Zlength_nonneg l). apply H; lia. }
      replace (nat_of_ascii (ascii_of a)) with (Z.to_nat a)
        by (symmetry; apply nat_of_ascii_ascii_of_z; exact Ha).
      rewrite Z2Nat.id by lia.
      simpl. reflexivity.
    + simpl in H1.
      rewrite Nat2Z.inj_succ.
      rewrite Znth_cons by lia.
      replace (Z.succ (Z.of_nat i) - 1) with (Z.of_nat i) by lia.
      apply IHl; auto.
      * apply char_range_tail with (a := a). exact H.
      * lia.
Qed.


(* ---------- Helper: flip_char corresponds to Upper/Lower on ascii ---------- *)

Local Close Scope string_scope.
Local Close Scope sac.

(* `flip_ascii` mirrors the spec's flip directly on Coq ascii. *)
Definition flip_ascii (c : ascii) : ascii :=
  if (nat_of_ascii "a" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "z")%nat
  then Upper c
  else if (nat_of_ascii "A" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "Z")%nat
       then Lower c else c.

Local Close Scope Z_scope.

Lemma nat_of_ascii_upper_eq : forall c,
  nat_of_ascii (Upper c) =
    if (nat_of_ascii "a" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "z")%nat
    then (nat_of_ascii c - 32)%nat else nat_of_ascii c.
Proof.
  intros c. unfold Upper.
  destruct ((nat_of_ascii "a" <=? nat_of_ascii c)%nat &&
            (nat_of_ascii c <=? nat_of_ascii "z")%nat) eqn:Hlow.
  - apply andb_prop in Hlow. destruct Hlow as [H1 H2].
    rewrite Nat.leb_le in H1, H2. simpl in H1, H2.
    simpl. rewrite nat_ascii_embedding.
    + reflexivity.
    + change (nat_of_ascii "a") with 97%nat in H1.
      change (nat_of_ascii "z") with 122%nat in H2.
      assert (Hlt : (nat_of_ascii c - 32 < 256)%nat) by lia.
      exact Hlt.
  - reflexivity.
Qed.

Lemma nat_of_ascii_lower_eq : forall c,
  nat_of_ascii (Lower c) =
    if (nat_of_ascii "A" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "Z")%nat
    then (nat_of_ascii c + 32)%nat else nat_of_ascii c.
Proof.
  intros c. unfold Lower.
  destruct ((nat_of_ascii "A" <=? nat_of_ascii c)%nat &&
            (nat_of_ascii c <=? nat_of_ascii "Z")%nat) eqn:Hup.
  - apply andb_prop in Hup. destruct Hup as [H1 H2].
    rewrite Nat.leb_le in H1, H2. simpl in H1, H2.
    simpl. rewrite nat_ascii_embedding.
    + reflexivity.
    + change (nat_of_ascii "A") with 65%nat in H1.
      change (nat_of_ascii "Z") with 90%nat in H2.
      assert (Hlt : (nat_of_ascii c + 32 < 256)%nat) by lia.
      exact Hlt.
  - reflexivity.
Qed.

Lemma nat_of_ascii_flip_ascii : forall c,
  nat_of_ascii (flip_ascii c) =
    if (nat_of_ascii "a" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "z")%nat
    then (nat_of_ascii c - 32)%nat
    else if (nat_of_ascii "A" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "Z")%nat
         then (nat_of_ascii c + 32)%nat else nat_of_ascii c.
Proof.
  intros c. unfold flip_ascii.
  destruct ((nat_of_ascii "a" <=? nat_of_ascii c)%nat &&
            (nat_of_ascii c <=? nat_of_ascii "z")%nat) eqn:Hlow.
  - rewrite nat_of_ascii_upper_eq. rewrite Hlow. reflexivity.
  - destruct ((nat_of_ascii "A" <=? nat_of_ascii c)%nat &&
              (nat_of_ascii c <=? nat_of_ascii "Z")%nat) eqn:Hup.
    + rewrite nat_of_ascii_lower_eq. rewrite Hup. reflexivity.
    + reflexivity.
Qed.

Local Open Scope Z_scope.

Lemma flip_char_range : forall z, 0 <= z <= 127 -> 0 <= flip_char z <= 127.
Proof.
  intros z Hz. unfold flip_char.
  destruct (Z.leb 97 z && Z.leb z 122) eqn:Hlow;
    destruct (Z.leb 65 z && Z.leb z 90) eqn:Hup; try lia.
  - apply andb_prop in Hlow. destruct Hlow. rewrite Z.leb_le in *. lia.
  - apply andb_prop in Hup. destruct Hup. rewrite Z.leb_le in *. lia.
Qed.

Lemma flip_ascii_char_bridge : forall z,
  0 <= z <= 127 ->
  flip_ascii (ascii_of z) = ascii_of (flip_char z).
Proof.
  intros z Hz.
  assert (Hn : nat_of_ascii (flip_ascii (ascii_of z)) = nat_of_ascii (ascii_of (flip_char z))).
  { rewrite nat_of_ascii_flip_ascii.
    rewrite nat_of_ascii_ascii_of_z by lia.
    rewrite nat_of_ascii_ascii_of_z by (apply flip_char_range; lia).
    unfold flip_char.
    destruct (Z.leb 97 z) eqn:H97; destruct (Z.leb z 122) eqn:H122;
      simpl; try rewrite Bool.andb_false_r; try rewrite Bool.andb_true_l;
    destruct (Z.leb 65 z) eqn:H65; destruct (Z.leb z 90) eqn:H90;
      simpl; try rewrite Bool.andb_false_l; try rewrite Bool.andb_true_l;
    try (rewrite Z2Nat.inj_sub by lia; reflexivity);
    try (rewrite Z2Nat.inj_add by lia; reflexivity);
    try reflexivity;
    try lia. }
  apply (f_equal ascii_of_nat) in Hn.
  rewrite !ascii_nat_embedding in Hn.
  exact Hn.
Qed.

(* ---------- Helper: problem_27_spec follows from pointwise flip_char ---------- *)

Lemma problem_27_spec_from_flip_char :
  forall (l out_l : list Z),
    Zlength l = Zlength out_l ->
    char_range l ->
    (forall i : Z, 0 <= i < Zlength l -> Znth i out_l 0 = flip_char (Znth i l 0)) ->
    problem_27_spec l out_l.
Proof.
  intros l out_l Hlen Hrange Hflip.
  unfold problem_27_spec.
  split.
  - rewrite !string_of_list_length.
    rewrite <- Hlen. reflexivity.
  - intros i c Hi Hget.
    assert (HiZ : Z.of_nat i < Zlength l).
    { rewrite <- string_of_list_length in Hi. rewrite Z2Nat.id by lia. lia. }
    assert (Hz : Znth (Z.of_nat i) l 0 = Z.of_nat (nat_of_ascii c)).
    { apply string_of_list_get_inv; auto. }
    rewrite <- Hz.
    rewrite (string_of_list_get out_l i) by (rewrite string_of_list_length; lia).
    rewrite Hflip by lia.
    rewrite flip_ascii_char_bridge by (apply Hrange; lia).
    destruct (IsLow c) eqn:Hlow; destruct (IsUp c) eqn:Hup.
    + (* impossible: both lower and upper *)
      unfold IsLow, IsUp in Hlow, Hup.
      destruct Hlow as [Hlow1 Hlow2]. destruct Hup as [Hup1 Hup2].
      exfalso. simpl in *. lia.
    + (* lower *)
      split; try tauto.
      unfold flip_ascii. rewrite Hlow. reflexivity.
    + (* upper *)
      split; try tauto.
      unfold flip_ascii. rewrite Hlow. rewrite Hup. reflexivity.
    + (* neither *)
      split; try tauto.
      unfold IsLow in Hlow. unfold IsUp in Hup.
      unfold flip_ascii.
      destruct ((nat_of_ascii "a" <=? nat_of_ascii c)%nat &&
                (nat_of_ascii c <=? nat_of_ascii "z")%nat) eqn:Hc1.
      * exfalso. apply andb_prop in Hc1. destruct Hc1.
        rewrite Nat.leb_le in *. simpl in *. tauto.
      * destruct ((nat_of_ascii "A" <=? nat_of_ascii c)%nat &&
                  (nat_of_ascii c <=? nat_of_ascii "Z")%nat) eqn:Hc2.
        -- exfalso. apply andb_prop in Hc2. destruct Hc2.
           rewrite Nat.leb_le in *. simpl in *. tauto.
        -- reflexivity.
Qed.

(* ---------- Helper: nonzero output follows from flip_char ---------- *)

Lemma flip_char_nonzero : forall z,
  0 <= z <= 127 -> z <> 0 -> flip_char z <> 0.
Proof.
  intros z Hz Hz0.
  unfold flip_char.
  destruct (Z.leb 97 z && Z.leb z 122) eqn:Hlow;
    destruct (Z.leb 65 z && Z.leb z 90) eqn:Hup.
  - apply andb_prop in Hlow, Hup. destruct Hlow as [H1 H2]. destruct Hup as [H3 H4].
    rewrite Z.leb_le in *. exfalso; lia.
  - apply andb_prop in Hlow. destruct Hlow. rewrite Z.leb_le in *. lia.
  - apply andb_prop in Hup. destruct Hup. rewrite Z.leb_le in *. lia.
  - lia.
Qed.

Local Open Scope string_scope.
Local Open Scope sac.


(* ---------- Manual witness proofs ---------- *)

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (retval_2 + 1)).
    sep_apply_r_atomic (CharArray.full_empty retval 0).
    entailer!.
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel ((&( "n" )) # Int |-> retval_2).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. lia.
    + dump_pre_spatial. intros k Hk. lia.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_dec k i).
      * rewrite app_Znth1 by lia. exact (H5 k l0).
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl. rewrite app_Znth1 by lia. reflexivity.
    + dump_pre_spatial. exact H6.
Qed.
