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
From SimpleC.EE.CAV.verify_20260613_14002430094_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Local Open Scope sac.

Lemma proof_of_p150_x_or_y_safety_wit_9 : p150_x_or_y_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - apply dump_spatial_left.
    assert (Hpos : 0 < i) by lia.
    assert (Hsq : i * i <= n_pre).
    { rewrite zdiv_equiv in H0; [|lia|lia].
      assert (H1' : i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
      assert (H2' : i * i <= i * (n_pre / i))
        by (apply (proj1 (Z.mul_le_mono_pos_l i (n_pre / i) i Hpos)); exact H0).
      lia. }
    clear - H2 H7 Hsq.
    nia.
  - apply dump_spatial_left.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_10 : p150_x_or_y_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - apply dump_spatial_left.
    assert (Hpos : 0 < i) by lia.
    assert (Hsq : i * i <= n_pre).
    { rewrite zdiv_equiv in H0; [|lia|lia].
      assert (H1' : i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
      assert (H2' : i * i <= i * (n_pre / i))
        by (apply (proj1 (Z.mul_le_mono_pos_l i (n_pre / i) i Hpos)); exact H0).
      lia. }
    clear - H2 H7 Hsq.
    nia.
  - apply dump_spatial_left.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left.
      assert (i < n_pre).
      { destruct (Z_lt_dec i n_pre) as [Hlt | Hnlt]; [assumption |].
        assert (i = n_pre) by lia.
        subst i.
        rewrite zdiv_equiv in H0; [|lia|lia].
        assert (n_pre / n_pre = 1) by (apply Z.div_same; lia).
        lia. }
      lia.
    + apply dump_spatial_left.
      intros Hcontra. exfalso. lia.
    + apply dump_spatial_left.
      rewrite zdiv_equiv in H0; [|lia|lia].
      assert (Hpos : 0 < i) by lia.
      assert (Hsq : i * i <= n_pre).
      { assert (H1' : i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
        assert (H2' : i * i <= i * (n_pre / i))
          by (apply (proj1 (Z.mul_le_mono_pos_l i (n_pre / i) i Hpos)); exact H0).
        lia. }
      exists i. repeat split; try lia; try assumption; try exact Hsq.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hilt : i < n_pre).
  { destruct (Z_lt_dec i n_pre) as [Hlt | Hnlt]; [assumption |].
    assert (i = n_pre) by lia.
    subst i.
    rewrite zdiv_equiv in H0; [|lia|lia].
    assert (n_pre / n_pre = 1) by (apply Z.div_same; lia).
    lia. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left. lia.
    + apply dump_spatial_left.
      intros Hsp d Hd.
      assert (d < i \/ d = i) as Hd_or by lia.
      destruct Hd_or as [Hdi | Hdi].
      * apply H9; [assumption | lia].
      * subst d. assumption.
    + apply dump_spatial_left.
      intros Hsp. apply H10 in Hsp. destruct Hsp as [d2 Hd2].
      exists d2. lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_3 : p150_x_or_y_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try solve [apply dump_spatial_left; first [lia | assumption | tauto]].
    all: apply dump_spatial_left; intros Hsp;
      match type of Hsp with
      | isp = 1 =>
          match goal with
          | H : isp = 1 -> forall d : Z, 2 <= d < i -> n_pre mod d <> 0 |- _ =>
              specialize (H Hsp); rename H into Hinv
          end;
          apply prime_alt; unfold prime'; split; [lia |];
          intros d Hd Hdiv;
          assert (Hmod : n_pre mod d = 0) by (apply Z.mod_divide; lia);
          destruct (Z_lt_dec d i) as [Hdi | Hdi];
          [ assert (Hrange : 2 <= d < i) by lia;
            specialize (Hinv d Hrange);
            contradiction
          | set (q := n_pre / d) in *;
            assert (Hq : n_pre = d * q) by (symmetry; apply Z_div_exact_2; lia);
            assert (Hq2 : 2 <= q) by nia;
            assert (Hq3 : q < i)
              by (assert (n_pre / i < i)
                    by (assert (n_pre ÷ i = n_pre / i) by (apply Z.quot_div; lia);
                        lia);
                  apply Zdiv_lt_upper_bound in H; [nia | lia]);
            assert (Hmodq : n_pre mod q = 0)
              by (rewrite Hq; rewrite Z.mul_comm; apply Z_mod_mult);
            assert (Hrangeq : 2 <= q < i) by lia;
            specialize (Hinv q Hrangeq);
            contradiction ]
      | isp = 0 =>
          match goal with
          | H : isp = 0 -> exists d : Z, _ |- _ =>
              apply H in Hsp;
              destruct Hsp as [d3 [[Hd1 Hd2] Hd3]];
              exists d3; repeat split; try lia; assumption
          end
      end.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    apply dump_spatial_left.
    unfold problem_150_spec.
    split.
    + intros Hprime. exfalso.
      apply H7 in H8.
      destruct H8 as [d [[Hd1 Hd2] Hd3]].
      apply prime_alt in Hprime.
      unfold prime' in Hprime.
      destruct Hprime as [_ Hp].
      specialize (Hp d).
      apply Hp; [lia | apply Z.mod_divide; lia].
    + intros _. reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof. Admitted. 

