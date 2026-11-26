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
From SimpleC.EE.CAV.verify_20260615_1135454331_p040_triples_sum_to_zero Require Import p040_triples_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p040_triples_sum_to_zero.
Local Open Scope sac.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_6 : p040_triples_sum_to_zero_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold triple_sum_int_range in H3.
    specialize (H3 i j k).
    lia.
  - dump_pre_spatial.
    unfold triple_sum_int_range in H3.
    specialize (H3 i j k).
    lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_7 : p040_triples_sum_to_zero_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold triple_sum_int_range in H3.
    specialize (H3 i j k).
    lia.
  - dump_pre_spatial.
    unfold triple_sum_int_range in H3.
    specialize (H3 i j k).
    lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_1 : p040_triples_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  eexists.
  eexists.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      unfold scanned_i.
      intros p q r Hp Hq Hr Hp0.
      lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_2 : p040_triples_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_j.
      split.
      * exact H7.
      * intros q r Hiq Hqr Hrn Hqj.
        lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_3 : p040_triples_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_k.
      split.
      * exact H8.
      * intros r Hjr Hrj1.
        lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_4 : p040_triples_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_40_spec.
      split.
      * intro _. reflexivity.
      * intro _.
        exists i, j, k.
        repeat split; try lia.
        exact H.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_5 : p040_triples_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_k in H10.
      destruct H10 as [Hj Hk].
      split.
      * exact Hj.
      * intros r Hjr Hrk1 Hz.
        assert (r <= k) by lia.
        destruct (Z.eq_dec r k) as [-> | Hneq].
        -- unfold triple_sum_zero in Hz.
           contradiction.
        -- apply (Hk r); lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_6 : p040_triples_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_k in H10.
      unfold scanned_j.
      destruct H10 as [Hj Hk].
      split.
      * destruct Hj as [Hi _]. exact Hi.
      * intros q r Hiq Hqr Hrn Hqj1 Hz.
        assert (q <= j) by lia.
        destruct (Z.eq_dec q j) as [-> | Hneq].
        -- apply (Hk r); lia.
        -- destruct Hj as [_ Hj'].
           apply (Hj' q r); lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_7 : p040_triples_sum_to_zero_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_j in H8.
      unfold scanned_i.
      destruct H8 as [Hi Hj].
      intros p q r Hp Hq Hr Hpi1 Hz.
      assert (p <= i) by lia.
      destruct (Z.eq_dec p i) as [-> | Hneq].
      * apply (Hj q r); lia.
      * apply (Hi p q r); lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_8 : p040_triples_sum_to_zero_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_40_spec.
      split.
      * intros (a & b & c & Hab & Hac & Hbc & Ha & Hb & Hc & Hsum).
        assert (Hord:
          (a < b < c) \/ (a < c < b) \/ (b < a < c) \/
          (b < c < a) \/ (c < a < b) \/ (c < b < a)) by lia.
        match goal with
        | Hscan : scanned_i _ _ _ |- _ =>
            unfold scanned_i in Hscan
        end.
        destruct Hord as [Habc | [Hacb | [Hbac | [Hbca | [Hcab | Hcba]]]]].
        -- specialize (H7 a b c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
           unfold triple_sum_zero in H7.
           contradiction.
        -- specialize (H7 a c b ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
           unfold triple_sum_zero in H7.
           rewrite Z.add_assoc in Hsum.
           rewrite (Z.add_comm (Znth c input_l 0) (Znth b input_l 0)) in Hsum.
           rewrite <- Z.add_assoc in Hsum.
           contradiction.
        -- specialize (H7 b a c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
           unfold triple_sum_zero in H7.
           rewrite (Z.add_comm (Znth b input_l 0) (Znth a input_l 0)) in Hsum.
           contradiction.
        -- specialize (H7 b c a ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
           unfold triple_sum_zero in H7.
           rewrite (Z.add_comm (Znth b input_l 0) (Znth c input_l 0)) in Hsum.
           rewrite Z.add_assoc in Hsum.
           rewrite (Z.add_comm (Znth c input_l 0) (Znth a input_l 0)) in Hsum.
           rewrite <- Z.add_assoc in Hsum.
           contradiction.
        -- specialize (H7 c a b ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
           unfold triple_sum_zero in H7.
           rewrite (Z.add_comm (Znth c input_l 0) (Znth a input_l 0)) in Hsum.
           contradiction.
        -- specialize (H7 c b a ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
           unfold triple_sum_zero in H7.
           rewrite (Z.add_comm (Znth c input_l 0) (Znth b input_l 0)) in Hsum.
           rewrite Z.add_assoc in Hsum.
           rewrite (Z.add_comm (Znth b input_l 0) (Znth a input_l 0)) in Hsum.
           rewrite <- Z.add_assoc in Hsum.
           contradiction.
      * intro Hfalse.
        exfalso.
        exact Hfalse.
Qed.
