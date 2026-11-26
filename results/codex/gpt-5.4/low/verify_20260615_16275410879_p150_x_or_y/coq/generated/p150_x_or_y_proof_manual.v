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
From SimpleC.EE.CAV.verify_20260615_16275410879_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Coq.ZArith.Znumtheory.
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
  - dump_pre_spatial.
    rewrite Z.quot_div_nonneg in H0 by lia.
    assert (Hi_sq : i * i <= n_pre).
    {
      eapply Z.le_trans.
      - apply Z.mul_le_mono_nonneg_l with (p := i).
        + lia.
        + exact H0.
      - pose proof (Z.div_mul_le n_pre i i) as Hdiv.
        assert (Hi_tmp : i * (n_pre / i) <= i * n_pre / i).
        { apply Hdiv; lia. }
        replace (i * n_pre) with (n_pre * i) in Hi_tmp by lia.
        rewrite Z.div_mul in Hi_tmp by lia.
        exact Hi_tmp.
    }
    assert (Hi_lt_n : i < n_pre) by nia.
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_10 : p150_x_or_y_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite Z.quot_div_nonneg in H0 by lia.
    assert (Hi_sq : i * i <= n_pre).
    {
      eapply Z.le_trans.
      - apply Z.mul_le_mono_nonneg_l with (p := i).
        + lia.
        + exact H0.
      - pose proof (Z.div_mul_le n_pre i i) as Hdiv.
        assert (Hi_tmp : i * (n_pre / i) <= i * n_pre / i).
        { apply Hdiv; lia. }
        replace (i * n_pre) with (n_pre * i) in Hi_tmp by lia.
        rewrite Z.div_mul in Hi_tmp by lia.
        exact Hi_tmp.
    }
    assert (Hi_lt_n : i < n_pre) by nia.
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Proof.
  pre_process; lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. nia.
    + dump_pre_spatial.
      rewrite Z.quot_div_nonneg in H0 by lia.
      assert (Hi_sq : i * i <= n_pre).
      {
        eapply Z.le_trans.
        - apply Z.mul_le_mono_nonneg_l with (p := i).
          * lia.
          * exact H0.
        - pose proof (Z.div_mul_le n_pre i i) as Hdiv.
          assert (Hi_tmp : i * (n_pre / i) <= i * n_pre / i).
          { apply Hdiv; lia. }
          replace (i * n_pre) with (n_pre * i) in Hi_tmp by lia.
          rewrite Z.div_mul in Hi_tmp by lia.
          exact Hi_tmp.
      }
      assert (Hi_lt_n : i < n_pre) by nia.
      lia.
    + dump_pre_spatial. nia.
    + dump_pre_spatial. nia.
    + dump_pre_spatial.
      intros Hcontra d Hd.
      inversion Hcontra.
    + dump_pre_spatial.
      intro Htrue.
      rewrite Z.quot_div_nonneg in H0 by lia.
      assert (Hi_sq : i * i <= n_pre).
      {
        eapply Z.le_trans.
        - apply Z.mul_le_mono_nonneg_l with (p := i).
          * lia.
          * exact H0.
        - pose proof (Z.div_mul_le n_pre i i) as Hdiv.
          assert (Hi_tmp : i * (n_pre / i) <= i * n_pre / i).
          { apply Hdiv; lia. }
          replace (i * n_pre) with (n_pre * i) in Hi_tmp by lia.
          rewrite Z.div_mul in Hi_tmp by lia.
          exact Hi_tmp.
      }
      assert (Hi_lt_n : i < n_pre) by nia.
      exists i.
      lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    dump_pre_spatial.
    intros Hisp1 d Hd.
    destruct (Z_lt_ge_dec d i) as [Hdlt | Hdge].
    + match goal with
      | Hnodiv : forall d : Z, _ -> _ <> 0 |- _ =>
          apply Hnodiv; lia
      end.
    + lia
Qed.

Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  pre_process.
  unfold problem_150_spec.
  split.
  - intro Hprime.
    rewrite Z.quot_div_nonneg in H by lia.
    apply prime_alt in Hprime.
    destruct Hprime as [_ Hprime].
    match goal with
    | Hdiv0 : (n_pre mod d_2 = 0)%Z,
      Hd2_lo : 2 <= d_2,
      Hd2_hi : d_2 < n_pre |- _ =>
        pose proof (Z.mod_divide n_pre d_2) as Hmod_div;
        assert (Hd2_nz : d_2 <> 0) by lia;
        specialize (Hmod_div Hd2_nz);
        assert (Hrange : 1 < d_2 < n_pre) by lia;
        specialize (Hprime d_2 Hrange);
        apply Hprime;
        exact Hmod_div Hdiv0
    end.
  - intro _.
    reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof.
  pre_process.
  unfold problem_150_spec.
  split.
  - intro _.
    reflexivity.
  - intro Hnprime.
    rewrite Z.quot_div_nonneg in H by lia.
    assert (Hgt1 : 1 < n_pre) by lia.
    pose proof (not_prime_divide n_pre Hgt1 Hnprime) as [d [Hd Hdiv]].
    assert (Hisp1 : isp = 1) by lia.
    destruct (Z_lt_ge_dec d i) as [Hdlt | Hdge].
    + match goal with
      | Hnodiv : forall d : Z, _ -> _ <> 0 |- _ =>
          pose proof (Zdivide_mod _ _ Hdiv) as Hmod0;
          specialize (Hnodiv d);
          contradiction (Hnodiv (conj (proj1 Hd) Hdlt))
      end.
    + set (q := n_pre / d).
      assert (Hq_div : (q | n_pre)).
      {
        exists d.
        unfold q.
        symmetry.
        apply Z_div_exact_2; try lia.
        apply Zdivide_mod.
        exact Hdiv.
      }
      assert (Hq_bounds : 0 < q < n_pre).
      {
        unfold q.
        apply Zdivide_Zdiv_lt_pos; lia.
      }
      assert (Hq_le_div : q <= n_pre / i).
      {
        unfold q.
        apply Z.div_le_compat_l; lia.
      }
      assert (Hq_lt_i : q < i) by lia.
      assert (Hq_ge_2 : 2 <= q) by lia.
      match goal with
      | Hnodiv : forall d : Z, _ -> _ <> 0 |- _ =>
          pose proof (Zdivide_mod _ _ Hq_div) as Hmod0;
          specialize (Hnodiv q);
          contradiction (Hnodiv (conj Hq_ge_2 Hq_lt_i))
      end.
Qed.
