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
From SimpleC.EE.CAV.verify_20260622_21201415807_p040_triples_sum_to_zero Require Import p040_triples_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p040_triples_sum_to_zero.
Local Open Scope sac.

Lemma z_trichotomy : forall a b : Z, a < b \/ a = b \/ b < a.
Proof. intros. lia. Qed.

Ltac dump_assum :=
  dump_pre_spatial; (assumption || lia).

Ltac extract_scanned_i_from_k :=
  match goal with
  | Hsk : scanned_k _ _ _ _ _ |- _ =>
    pose proof Hsk as Hsk1;
    unfold scanned_k in Hsk1;
    destruct Hsk1 as [Hsj1 _];
    unfold scanned_j in Hsj1;
    destruct Hsj1 as [Hsi1 _]
  | Hsk : scanned_j _ _ _ _ /\ _ |- _ =>
    pose proof Hsk as Hsk1;
    destruct Hsk1 as [Hsj1 _];
    unfold scanned_j in Hsj1;
    destruct Hsj1 as [Hsi1 _]
  | Hsk : (scanned_i _ _ _ /\ _) /\ _ |- _ =>
    pose proof Hsk as Hsk1;
    destruct Hsk1 as [Hsj1 _];
    destruct Hsj1 as [Hsi1 _]
  end.

Ltac extract_scanned_i_from_j :=
  match goal with
  | Hsj : scanned_j _ _ _ _ |- _ =>
    pose proof Hsj as Hsj1;
    unfold scanned_j in Hsj1;
    destruct Hsj1 as [Hsi1 _]
  | Hsj : scanned_i _ _ _ /\ _ |- _ =>
    pose proof Hsj as Hsj1;
    destruct Hsj1 as [Hsi1 _]
  end.

Ltac get_scanned_j_second Hname :=
  match goal with
  | Hsj : scanned_j _ _ _ _ |- _ =>
    pose proof Hsj as Hname;
    unfold scanned_j in Hname;
    destruct Hname as [_ Hname]
  | Hsj : scanned_i _ _ _ /\ _ |- _ =>
    pose proof Hsj as Hname;
    destruct Hname as [_ Hname]
  end.

Ltac get_scanned_k_second Hname :=
  match goal with
  | Hsk : scanned_k _ _ _ _ _ |- _ =>
    pose proof Hsk as Hname;
    unfold scanned_k in Hname;
    destruct Hname as [_ Hname]
  | Hsk : scanned_j _ _ _ _ /\ _ |- _ =>
    pose proof Hsk as Hname;
    destruct Hname as [_ Hname]
  | Hsk : (scanned_i _ _ _ /\ _) /\ _ |- _ =>
    pose proof Hsk as Hname;
    destruct Hname as [_ Hname]
  end.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_6 : p040_triples_sum_to_zero_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Htri : triple_sum_int_range _ _ ,
      Hi : 0 <= i,
      Hij1 : (i + 1) <= j,
      Hjk1 : (j + 1) <= k,
      Hk : k < l_size_pre |- _ =>
      assert (Hij: i < j) by lia;
      assert (Hjk: j < k) by lia;
      specialize (Htri i j k (conj Hi Hij) Hjk Hk);
      destruct Htri as [_ Hrange];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | Htri : triple_sum_int_range _ _ ,
      Hi : 0 <= i,
      Hij1 : (i + 1) <= j,
      Hjk1 : (j + 1) <= k,
      Hk : k < l_size_pre |- _ =>
      assert (Hij: i < j) by lia;
      assert (Hjk: j < k) by lia;
      specialize (Htri i j k (conj Hi Hij) Hjk Hk);
      destruct Htri as [_ Hrange];
      lia
    end.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_7 : p040_triples_sum_to_zero_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Htri : triple_sum_int_range _ _ ,
      Hi : 0 <= i,
      Hij1 : (i + 1) <= j,
      Hjk1 : (j + 1) <= k,
      Hk : k < l_size_pre |- _ =>
      assert (Hij: i < j) by lia;
      assert (Hjk: j < k) by lia;
      specialize (Htri i j k (conj Hi Hij) Hjk Hk);
      destruct Htri as [Hrange _];
      lia
    end.
  - dump_pre_spatial.
    match goal with
    | Htri : triple_sum_int_range _ _ ,
      Hi : 0 <= i,
      Hij1 : (i + 1) <= j,
      Hjk1 : (j + 1) <= k,
      Hk : k < l_size_pre |- _ =>
      assert (Hij: i < j) by lia;
      assert (Hjk: j < k) by lia;
      specialize (Htri i j k (conj Hi Hij) Hjk Hk);
      destruct Htri as [Hrange _];
      lia
    end.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_1 : p040_triples_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try dump_assum.
    + dump_pre_spatial.
      unfold scanned_i.
      intros p q r Hpq Hqr Hrn Hpi.
      destruct Hpq as [Hp _].
      exfalso. lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_2 : p040_triples_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try dump_assum.
    + dump_pre_spatial.
      unfold scanned_j.
      split.
      * assumption.
      * intros q r Hiq Hqr Hrn Hqj.
        exfalso. lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_3 : p040_triples_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try dump_assum.
    + dump_pre_spatial.
      unfold scanned_k.
      split.
      * assumption.
      * intros r Hjr Hrk.
        exfalso. lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_4 : p040_triples_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    apply store_int_undef_store_int.
  - split_pures; try dump_assum.
    + (* scanned_i input_l l_size_pre i *)
      dump_pre_spatial.
      extract_scanned_i_from_k.
      assumption.
    + (* scanned_j input_l l_size_pre i (j+1) *)
      dump_pre_spatial.
      unfold scanned_j.
      split.
      * extract_scanned_i_from_k.
        assumption.
      * intros q r Hiq Hqr Hrn Hqj.
        intros Hcontra.
        assert (Hcase: q < j \/ q = j) by lia.
        destruct Hcase.
        -- (* q < j: from scanned_j *)
           get_scanned_j_second Hsj2;
           apply (Hsj2 q r Hiq Hqr Hrn);
           [ assumption | exact Hcontra ].
        -- (* q = j: from scanned_k *)
           subst q.
           get_scanned_k_second Hk;
           apply (Hk r Hqr);
           [ lia | exact Hcontra ].
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_5 : p040_triples_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try dump_assum.
    + dump_pre_spatial.
      unfold scanned_k.
      split.
      * assumption.
      * intros r Hjr Hrk.
        intros Hcontra.
        assert (Hcase: r < k \/ r = k) by lia.
        destruct Hcase.
        -- (* r < k: from scanned_k *)
           get_scanned_k_second Hk;
           apply (Hk r Hjr);
           [ lia | exact Hcontra ].
        -- (* r = k: sum != 0 *)
           subst r.
           unfold triple_sum_zero in Hcontra.
           lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_6 : p040_triples_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    apply store_int_undef_store_int.
  - split_pures; try dump_assum.
    + (* scanned_i input_l l_size_pre (i+1) *)
      dump_pre_spatial.
      unfold scanned_i.
      intros a b c Hab Hbc Hcn Hai.
      intros Hcontra.
      assert (Hcase: a < i \/ a = i) by lia.
      destruct Hcase.
      -- (* a < i: from scanned_i inside scanned_j *)
         match goal with
         | Hsj : scanned_j _ _ _ _ |- _ =>
           pose proof Hsj as Hsj1;
           unfold scanned_j in Hsj1;
           destruct Hsj1 as [Hsi _];
           apply (Hsi a b c);
           [ assumption | assumption | exact Hcn | lia | exact Hcontra ]
         | Hsj : scanned_i _ _ _ /\ _ |- _ =>
           pose proof Hsj as Hsj1;
           destruct Hsj1 as [Hsi _];
           apply (Hsi a b c);
           [ assumption | assumption | exact Hcn | lia | exact Hcontra ]
         end.
      -- (* a = i: from scanned_j's second part *)
         subst a.
         get_scanned_j_second Hsj2;
         apply (Hsj2 b c);
         [ lia | exact Hbc | exact Hcn | lia | exact Hcontra ].
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_1 : p040_triples_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength input_l = l_size_pre) by exact Hlen.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try dump_assum.
    + dump_pre_spatial.
      unfold problem_40_spec.
      rewrite HlenZ.
      split.
      * intro Hcontra.
        destruct Hcontra as [a [b [c [Hab [Hac [Hbc [Ha [Hb [Hc Hsum]]]]]]]]].
        assert (Hsi : forall p q r : Z,
          0 <= p < q -> q < r -> r < l_size_pre -> p < i -> ~ triple_sum_zero input_l p q r)
          by (first [ assumption
                     | match goal with H : scanned_i _ _ _ |- _ => unfold scanned_i; exact H end ]).
        destruct (z_trichotomy a b) as [Hab2 | [Hab2 | Hab2]].
        { (* a < b *)
          destruct (z_trichotomy b c) as [Hbc2 | [Hbc2 | Hbc2]].
          { (* a < b < c *)
            assert (Hpi: a < i) by lia.
            specialize (Hsi a b c (conj (proj1 Ha) Hab2) Hbc2 (proj2 Hc) Hpi).
            unfold triple_sum_zero in Hsi.
            unfold triple_sum_zero in Hsum. lia. }
          { (* b = c, impossible *)
            exfalso. apply Hbc. exact Hbc2. }
          { (* c < b, need to compare a and c *)
            destruct (z_trichotomy a c) as [Hac2 | [Hac2 | Hac2]].
            { (* a < c < b *)
              assert (Hpi: a < i) by lia.
              specialize (Hsi a c b (conj (proj1 Ha) Hac2) Hbc2 (proj2 Hb) Hpi).
              unfold triple_sum_zero in Hsi.
              unfold triple_sum_zero in Hsum. lia. }
            { (* a = c, impossible *)
              exfalso. apply Hac. exact Hac2. }
            { (* c < a < b *)
              assert (Hpi: c < i) by lia.
              specialize (Hsi c a b (conj (proj1 Hc) Hac2) Hab2 (proj2 Hb) Hpi).
              unfold triple_sum_zero in Hsi.
              unfold triple_sum_zero in Hsum. lia. } } }
        { (* a = b, impossible *)
          exfalso. apply Hab. exact Hab2. }
        { (* b < a *)
          destruct (z_trichotomy a c) as [Hac2 | [Hac2 | Hac2]].
          { (* b < a < c *)
            assert (Hpi: b < i) by lia.
            specialize (Hsi b a c (conj (proj1 Hb) Hab2) Hac2 (proj2 Hc) Hpi).
            unfold triple_sum_zero in Hsi.
            unfold triple_sum_zero in Hsum. lia. }
          { (* a = c, impossible *)
            exfalso. apply Hac. exact Hac2. }
          { (* c < a, and b < a *)
            destruct (z_trichotomy b c) as [Hbc2 | [Hbc2 | Hbc2]].
            { (* b < c < a *)
              assert (Hpi: b < i) by lia.
              specialize (Hsi b c a (conj (proj1 Hb) Hbc2) Hac2 (proj2 Ha) Hpi).
              unfold triple_sum_zero in Hsi.
              unfold triple_sum_zero in Hsum. lia. }
            { (* b = c, impossible *)
              exfalso. apply Hbc. exact Hbc2. }
            { (* c < b < a *)
              assert (Hpi: c < i) by lia.
              specialize (Hsi c b a (conj (proj1 Hc) Hbc2) Hab2 (proj2 Ha) Hpi).
              unfold triple_sum_zero in Hsi.
              unfold triple_sum_zero in Hsum. lia. } } }
      * intro Hcontra. discriminate.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_2 : p040_triples_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength input_l = l_size_pre) by exact Hlen.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; try dump_assum.
    + dump_pre_spatial.
      unfold problem_40_spec.
      rewrite HlenZ.
      split.
      * intros. reflexivity.
      * intros.
        exists i, j, k.
        repeat (split; try lia).
Qed.
