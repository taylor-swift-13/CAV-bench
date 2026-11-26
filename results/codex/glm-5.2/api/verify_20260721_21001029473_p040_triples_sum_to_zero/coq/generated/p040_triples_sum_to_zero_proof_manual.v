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
From SimpleC.EE.CAV.verify_20260721_21001029473_p040_triples_sum_to_zero Require Import p040_triples_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p040_triples_sum_to_zero.
Local Open Scope sac.

Ltac solve_pure := first
  [ assumption
  | match goal with H: triple_sum_int_range ?a ?b |- _ => exact H end
  | match goal with H: scanned_i ?a ?b ?c |- _ => exact H end
  | match goal with H: scanned_j ?a ?b ?c ?d |- _ => exact H end
  | match goal with H: scanned_k ?a ?b ?c ?d ?e |- _ => exact H end
  | exact I
  | lia ].

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_6 : p040_triples_sum_to_zero_safety_wit_6.
Proof.
  intros l_size_pre l_pre input_l k j i.
  Intros_p Hk. Intros_p H0. Intros_p H1. Intros_p H2. Intros_p H3.
  Intros_p H4. Intros_p H5. Intros_p H6. Intros_p H7. Intros_p H8.
  Intros_p H9.
  split_pures.
  - dump_pre_spatial.
    assert (Hij : 0 <= i /\ i < j) by lia.
    assert (Hjk : j < k) by lia.
    destruct (H9 i j k Hij Hjk Hk) as [[_ _] [Hmin Hmax]].
    exact Hmax.
  - dump_pre_spatial.
    assert (Hij : 0 <= i /\ i < j) by lia.
    assert (Hjk : j < k) by lia.
    destruct (H9 i j k Hij Hjk Hk) as [[_ _] [Hmin Hmax]].
    exact Hmin.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_7 : p040_triples_sum_to_zero_safety_wit_7.
Proof.
  intros l_size_pre l_pre input_l k j i.
  Intros_p Hk. Intros_p H0. Intros_p H1. Intros_p H2. Intros_p H3.
  Intros_p H4. Intros_p H5. Intros_p H6. Intros_p H7. Intros_p H8.
  Intros_p H9.
  split_pures.
  - dump_pre_spatial.
    assert (Hij : 0 <= i /\ i < j) by lia.
    assert (Hjk : j < k) by lia.
    destruct (H9 i j k Hij Hjk Hk) as [[Hpair_min Hpair_max] _].
    exact Hpair_max.
  - dump_pre_spatial.
    assert (Hij : 0 <= i /\ i < j) by lia.
    assert (Hjk : j < k) by lia.
    destruct (H9 i j k Hij Hjk Hk) as [[Hpair_min Hpair_max] _].
    exact Hpair_min.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_1 : p040_triples_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve_pure.
    unfold scanned_i.
    intros p q r [Hple Hpqlt] Hqrlt Hrltn Hpneg.
    lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_2 : p040_triples_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve_pure.
    unfold scanned_j.
    split.
    * match goal with H: scanned_i ?a ?b ?c |- _ => exact H end.
    * intros q r Hiq Hqr Hrn Hqj.
      exfalso. lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_3 : p040_triples_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve_pure.
    unfold scanned_k.
    split.
    * match goal with H: scanned_j ?a ?b ?c ?d |- _ => exact H end.
    * intros r Hjr Hrk.
      exfalso. lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_4 : p040_triples_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve_pure.
    unfold scanned_j.
    split.
    * match goal with H: scanned_k ?a ?b ?c ?d ?e |- _ =>
        unfold scanned_k in H; destruct H as [Hsj _];
        unfold scanned_j in Hsj; destruct Hsj as [Hsi _]; exact Hsi
      end.
    * intros q r Hiq Hqr Hrn Hqj1.
      destruct (Z.eq_dec q j) as [Hqeqj | Hqnej].
      -- subst q.
         match goal with H: scanned_k ?a ?b ?c ?d ?e |- _ =>
           unfold scanned_k in H; destruct H as [_ Hsk]; apply Hsk; [exact Hqr | lia]
         end.
      -- match goal with H: scanned_k ?a ?b ?c ?d ?e |- _ =>
           unfold scanned_k in H; destruct H as [Hsj _];
           unfold scanned_j in Hsj; destruct Hsj as [_ Hsj'];
           apply Hsj'; [exact Hiq | exact Hqr | exact Hrn | lia]
         end.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_5 : p040_triples_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve_pure.
    unfold scanned_k.
    split.
    * match goal with H: scanned_k ?a ?b ?c ?d ?e |- _ =>
        unfold scanned_k in H; destruct H as [Hsj _]; exact Hsj
      end.
    * intros r Hjr Hrk1.
      destruct (Z.eq_dec r k) as [Hreq | Hrneq].
      -- subst r.
         unfold triple_sum_zero.
         match goal with H: Znth ?x ?y 0 + Znth ?u ?v 0 + Znth ?w ?z 0 <> 0 |- _ => lia end.
      -- match goal with H: scanned_k ?a ?b ?c ?d ?e |- _ =>
           unfold scanned_k in H; destruct H as [_ Hsk]; apply Hsk; [exact Hjr | lia]
         end.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_6 : p040_triples_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve_pure.
    unfold scanned_i.
    intros p q r [Hp0 Hpq] Hqr Hrn Hpi1.
    destruct (Z.eq_dec p i) as [Hpeq | Hpneq].
    * subst p.
      match goal with H: scanned_j ?a ?b ?c ?d |- _ =>
        unfold scanned_j in H; destruct H as [_ Hsj']; apply Hsj';
        [exact Hpq | exact Hqr | exact Hrn | lia]
      end.
    * match goal with H: scanned_j ?a ?b ?c ?d |- _ =>
        unfold scanned_j in H; destruct H as [Hsi _];
        unfold scanned_i in Hsi;
        apply Hsi; [split; assumption | exact Hqr | exact Hrn | lia]
      end.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_1 : p040_triples_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve_pure.
    unfold problem_40_spec.
    split.
    * intros Hexist.
      destruct Hexist as [i' [j' [k' Hconj]]].
      destruct Hconj as [Hne1 [Hne2 [Hne3 [[Hi'0 Hi'n] [[Hj'0 Hj'n] [[Hk'0 Hk'n] Hsum]]]]]].
      exfalso.
      match goal with Hsi: scanned_i ?l ?n ?i |- _ =>
        unfold scanned_i in Hsi;
        destruct (Z_lt_le_dec i' j') as [Hij | Hji];
        destruct (Z_lt_le_dec j' k') as [Hjk | Hkj];
        destruct (Z_lt_le_dec i' k') as [Hik | Hki];
        first
          [ apply (Hsi i' j' k'); [split; lia | lia | lia | lia | unfold triple_sum_zero; lia]
          | apply (Hsi i' k' j'); [split; lia | lia | lia | lia | unfold triple_sum_zero; lia]
          | apply (Hsi j' i' k'); [split; lia | lia | lia | lia | unfold triple_sum_zero; lia]
          | apply (Hsi j' k' i'); [split; lia | lia | lia | lia | unfold triple_sum_zero; lia]
          | apply (Hsi k' i' j'); [split; lia | lia | lia | lia | unfold triple_sum_zero; lia]
          | apply (Hsi k' j' i'); [split; lia | lia | lia | lia | unfold triple_sum_zero; lia] ]
      end.
    * intros Hcontra. discriminate Hcontra.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_2 : p040_triples_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve_pure.
    unfold problem_40_spec.
    split.
    * intros _. reflexivity.
    * intros _.
      exists i. exists j. exists k.
      repeat split; try lia; try assumption.
Qed.
