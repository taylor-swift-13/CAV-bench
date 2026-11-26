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
From SimpleC.EE.CAV.proof_20260623_20355022508_p040_triples_sum_to_zero Require Import p040_triples_sum_to_zero_goal.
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
  match goal with
  | H: triple_sum_int_range _ _ |- _ =>
      unfold triple_sum_int_range in H;
      specialize (H i j k)
  end.
  assert (0 <= i < j) by lia.
  assert (j < k) by lia.
  assert (k < l_size_pre) by lia.
  split_pures; [dump_pre_spatial | dump_pre_spatial]; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_7 : p040_triples_sum_to_zero_safety_wit_7.
Proof.
  pre_process.
  match goal with
  | H: triple_sum_int_range _ _ |- _ =>
      unfold triple_sum_int_range in H;
      specialize (H i j k)
  end.
  assert (0 <= i < j) by lia.
  assert (j < k) by lia.
  assert (k < l_size_pre) by lia.
  split_pures; [dump_pre_spatial | dump_pre_spatial]; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_1 : p040_triples_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | H: triple_sum_int_range _ _ |- _ => exact H
      end.
    + dump_pre_spatial.
      unfold scanned_i, triple_sum_zero.
      intros p q r Hp Hq Hr Hp0.
      lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_2 : p040_triples_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | H: triple_sum_int_range _ _ |- _ => exact H
      end.
    + dump_pre_spatial.
      unfold scanned_j.
      split.
      * match goal with
        | H: scanned_i _ _ _ |- _ => exact H
        end.
      * intros q r Hiq Hqr Hrn Hqj.
        unfold not, triple_sum_zero.
        intros.
        lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_3 : p040_triples_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | H: triple_sum_int_range _ _ |- _ => exact H
      end.
    + dump_pre_spatial.
      unfold scanned_k.
      split.
      * match goal with
        | H: scanned_j _ _ _ _ |- _ => exact H
        end.
      * intros r Hjr Hrk.
        unfold not, triple_sum_zero.
        intros.
        lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_4 : p040_triples_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    sep_apply store_int_undef_store_int.
    cancel (((&( "k" )) # Int |->_)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | H: triple_sum_int_range _ _ |- _ => exact H
      end.
    + dump_pre_spatial.
      match goal with
      | H: scanned_k _ _ _ _ _ |- _ =>
          unfold scanned_k in H; destruct H as [Hj Hk]
      end.
      unfold scanned_j in *.
      destruct Hj as [Hi Hj].
      split.
      * exact Hi.
      * intros q r Hiq Hqr Hrn Hqj.
        assert (Hcases: q < j \/ q = j) by lia.
        destruct Hcases as [Hlt | Heq].
        -- eapply Hj; lia.
        -- subst q.
           assert (r < k) by lia.
           eapply Hk; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_5 : p040_triples_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | H: triple_sum_int_range _ _ |- _ => exact H
      end.
    + dump_pre_spatial.
      match goal with
      | H: scanned_k _ _ _ _ _ |- _ =>
          unfold scanned_k in H; destruct H as [Hj Hk]
      end.
      split; [exact Hj |].
      intros r Hjr Hrk1.
      assert (Hcases: r < k \/ r = k) by lia.
      destruct Hcases as [Hlt | Heq].
      * eapply Hk; lia.
      * subst r.
        unfold not, triple_sum_zero.
        intros.
        lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_6 : p040_triples_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    sep_apply store_int_undef_store_int.
    cancel (((&( "j" )) # Int |->_)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | H: triple_sum_int_range _ _ |- _ => exact H
      end.
    + dump_pre_spatial.
      match goal with
      | H: scanned_j _ _ _ _ |- _ =>
          unfold scanned_j in H; destruct H as [Hi Hj]
      end.
      unfold scanned_i.
      intros p q r Hp Hq Hr Hpi.
      assert (Hcases: p < i \/ p = i) by lia.
      destruct Hcases as [Hlt | Heq].
      * eapply Hi; lia.
      * subst p.
        assert (q < j) by lia.
        eapply Hj; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_1 : p040_triples_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  left.
  split.
  - reflexivity.
  - split.
    + unfold problem_40_spec.
      simpl.
      split.
      * intros [a [b [c [Hab [Hac [Hbc [Ha [Hb [Hc Hsum]]]]]]]]].
        assert (Hor:
          (a < b /\ b < c) \/
          (a < c /\ c < b) \/
          (b < a /\ a < c) \/
          (b < c /\ c < a) \/
          (c < a /\ a < b) \/
          (c < b /\ b < a)) by lia.
        match goal with
        | Hscan: scanned_i _ _ _ |- _ =>
            pose proof Hscan as Hscan0;
            unfold scanned_i in Hscan0
        end.
        assert (i = l_size_pre) by lia.
        subst i.
        destruct Hor as
          [[Hab' Hbc']
          | [[Hac' Hcb']
          | [[Hba' Hac']
          | [[Hbc' Hca']
          | [[Hca' Hab']
          | [Hcb' Hba']]]]]].
        -- specialize (Hscan0 a b c).
           assert (Hnot: ~ triple_sum_zero input_l a b c).
           { apply Hscan0; rewrite Hlen in *; lia. }
           exfalso. apply Hnot. unfold triple_sum_zero. lia.
        -- specialize (Hscan0 a c b).
           assert (Hnot: ~ triple_sum_zero input_l a c b).
           { apply Hscan0; rewrite Hlen in *; lia. }
           exfalso. apply Hnot. unfold triple_sum_zero. lia.
        -- specialize (Hscan0 b a c).
           assert (Hnot: ~ triple_sum_zero input_l b a c).
           { apply Hscan0; rewrite Hlen in *; lia. }
           exfalso. apply Hnot. unfold triple_sum_zero. lia.
        -- specialize (Hscan0 b c a).
           assert (Hnot: ~ triple_sum_zero input_l b c a).
           { apply Hscan0; rewrite Hlen in *; lia. }
           exfalso. apply Hnot. unfold triple_sum_zero. lia.
        -- specialize (Hscan0 c a b).
           assert (Hnot: ~ triple_sum_zero input_l c a b).
           { apply Hscan0; rewrite Hlen in *; lia. }
           exfalso. apply Hnot. unfold triple_sum_zero. lia.
        -- specialize (Hscan0 c b a).
           assert (Hnot: ~ triple_sum_zero input_l c b a).
           { apply Hscan0; rewrite Hlen in *; lia. }
           exfalso. apply Hnot. unfold triple_sum_zero. lia.
      * intros Hcontra. discriminate.
    + match goal with
      | Hfull: IntArray.full _ _ _ _ |- _ => exact Hfull
      end.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_2 : p040_triples_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  right.
  split.
  - discriminate.
  - split.
    + unfold problem_40_spec.
      simpl.
      split.
      * intros _. reflexivity.
      * intros _.
        exists i, j, k.
        repeat split; try (rewrite Hlen; lia); try lia.
    + match goal with
      | Hfull: IntArray.full _ _ _ _ |- _ => exact Hfull
      end.
Qed.
