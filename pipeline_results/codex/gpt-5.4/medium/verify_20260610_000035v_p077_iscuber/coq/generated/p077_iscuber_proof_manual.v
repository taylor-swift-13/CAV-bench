Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Lqa.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260610_000035v_p077_iscuber Require Import p077_iscuber_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p077_iscuber.
Local Open Scope sac.

Lemma proof_of_p077_iscuber_safety_wit_2 : p077_iscuber_safety_wit_2.
Proof.
  unfold p077_iscuber_safety_wit_2.
  pre_process.
Qed.

Lemma proof_of_p077_iscuber_safety_wit_13 : p077_iscuber_safety_wit_13.
Proof.
  unfold p077_iscuber_safety_wit_13.
  pre_process.
  entailer!.
  assert (Hqi : 0 <= target ÷ i) by (apply Z.quot_pos; lia).
  rewrite Z.quot_div_nonneg in H; [|exact Hqi|lia].
  rewrite Z.quot_div_nonneg in H; [|lia|lia].
  assert (Hi : 0 < i) by lia.
  assert (Hii : i * i <= target / i).
  {
    assert (Htmp : i * i <= (target / i / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i / i * i) with (i * ((target / i) / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  assert (Hcube : i * i * i <= target).
  {
    assert (Htmp : i * i * i <= (target / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i * i) with (i * (target / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  nia.
Qed.

Lemma proof_of_p077_iscuber_safety_wit_14 : p077_iscuber_safety_wit_14.
Proof.
  unfold p077_iscuber_safety_wit_14.
  pre_process.
  entailer!.
  assert (Hqi : 0 <= target ÷ i) by (apply Z.quot_pos; lia).
  rewrite Z.quot_div_nonneg in H; [|exact Hqi|lia].
  rewrite Z.quot_div_nonneg in H; [|lia|lia].
  assert (Hi : 0 < i) by lia.
  assert (Hii : i * i <= target / i).
  {
    assert (Htmp : i * i <= (target / i / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i / i * i) with (i * ((target / i) / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  assert (Hsqr : i * i <= target).
  {
    eapply Z.le_trans; [exact Hii|].
    apply Z.div_le_upper_bound with (q := target); nia.
  }
  nia.
Qed.

Lemma proof_of_p077_iscuber_safety_wit_15 : p077_iscuber_safety_wit_15.
Proof.
  unfold p077_iscuber_safety_wit_15.
  pre_process.
  entailer!.
  assert (Hqi : 0 <= target ÷ i) by (apply Z.quot_pos; lia).
  rewrite Z.quot_div_nonneg in H; [|exact Hqi|lia].
  rewrite Z.quot_div_nonneg in H; [|lia|lia].
  assert (Hi : 0 < i) by lia.
  assert (Hii : i * i <= target / i).
  {
    assert (Htmp : i * i <= (target / i / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i / i * i) with (i * ((target / i) / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  assert (Hcube : i * i * i <= target).
  {
    assert (Htmp : i * i * i <= (target / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i * i) with (i * (target / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  nia.
Qed.

Lemma proof_of_p077_iscuber_safety_wit_16 : p077_iscuber_safety_wit_16.
Proof.
  unfold p077_iscuber_safety_wit_16.
  pre_process.
  entailer!.
  assert (Hqi : 0 <= target ÷ i) by (apply Z.quot_pos; lia).
  rewrite Z.quot_div_nonneg in H; [|exact Hqi|lia].
  rewrite Z.quot_div_nonneg in H; [|lia|lia].
  assert (Hi : 0 < i) by lia.
  assert (Hii : i * i <= target / i).
  {
    assert (Htmp : i * i <= (target / i / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i / i * i) with (i * ((target / i) / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  assert (Hsqr : i * i <= target).
  {
    eapply Z.le_trans; [exact Hii|].
    apply Z.div_le_upper_bound with (q := target); nia.
  }
  nia.
Qed.

Lemma proof_of_p077_iscuber_safety_wit_19 : p077_iscuber_safety_wit_19.
Proof.
  unfold p077_iscuber_safety_wit_19.
  pre_process.
  entailer!.
  assert (Hqi : 0 <= target ÷ i) by (apply Z.quot_pos; lia).
  rewrite Z.quot_div_nonneg in H0; [|exact Hqi|lia].
  rewrite Z.quot_div_nonneg in H0; [|lia|lia].
  assert (Hi : 0 < i) by lia.
  assert (Hii : i * i <= target / i).
  {
    assert (Htmp : i * i <= (target / i / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i / i * i) with (i * ((target / i) / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  assert (Hcube : i * i * i <= target).
  {
    assert (Htmp : i * i * i <= (target / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i * i) with (i * (target / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  nia.
Qed.

Lemma proof_of_p077_iscuber_safety_wit_20 : p077_iscuber_safety_wit_20.
Proof.
  unfold p077_iscuber_safety_wit_20.
  pre_process.
  entailer!.
  assert (Hqi : 0 <= target ÷ i) by (apply Z.quot_pos; lia).
  rewrite Z.quot_div_nonneg in H0; [|exact Hqi|lia].
  rewrite Z.quot_div_nonneg in H0; [|lia|lia].
  assert (Hi : 0 < i) by lia.
  assert (Hii : i * i <= target / i).
  {
    assert (Htmp : i * i <= (target / i / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i / i * i) with (i * ((target / i) / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  assert (Hcube : i * i * i <= target).
  {
    assert (Htmp : i * i * i <= (target / i) * i).
    {
      apply Z.mul_le_mono_nonneg_r; lia.
    }
    eapply Z.le_trans; [exact Htmp|].
    replace (target / i * i) with (i * (target / i)) by ring.
    apply Z.mul_div_le; lia.
  }
  nia.
Qed.

Lemma proof_of_p077_iscuber_entail_wit_1_1 : p077_iscuber_entail_wit_1_1.
Proof.
  unfold p077_iscuber_entail_wit_1_1.
  pre_process.
  left.
  inversion H2; subst.
  repeat split; simpl; try lia; try tauto; try exact H3.
  - hnf; intros Hbad; discriminate Hbad.
  - hnf; intro Hcmp; apply Z.compare_gt_iff in Hcmp; lia.
  - hnf; intro Hcmp; apply Z.compare_gt_iff in Hcmp; lia.
  - hnf; intros x; left; lia.
Qed.

Lemma proof_of_p077_iscuber_entail_wit_1_2 : p077_iscuber_entail_wit_1_2.
Proof.
  unfold p077_iscuber_entail_wit_1_2.
  pre_process.
  right.
  inversion H2; subst.
  repeat split; simpl; try lia; try tauto; try exact H3.
  - hnf; intros Hbad; discriminate Hbad.
  - hnf; intro Hcmp; apply Z.compare_gt_iff in Hcmp; lia.
  - hnf; intro Hcmp; apply Z.compare_gt_iff in Hcmp; lia.
  - hnf; intros x; left; lia.
Qed.

Lemma proof_of_p077_iscuber_return_wit_5 : p077_iscuber_return_wit_5.
Proof.
  unfold p077_iscuber_return_wit_5, problem_77_spec, cube_integer.
  pre_process.
  right.
  inversion H2; subst.
  repeat split; simpl; try lia; try tauto; try exact H0.
  all: hnf.
  all: try lia.
  split; intros.
  exists 0; lia.
  destruct H4 as [x Hx]; lia.
Qed.
