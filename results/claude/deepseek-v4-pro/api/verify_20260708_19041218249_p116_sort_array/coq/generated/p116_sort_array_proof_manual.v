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
From SimpleC.EE.CAV.verify_20260708_19041218249_p116_sort_array Require Import p116_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p116_sort_array.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof. unfold abs_return_wit_1; intros; entailer!. Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof. unfold abs_return_wit_2; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_safety_wit_14 : p116_sort_array_safety_wit_14.
Proof.
  unfold p116_sort_array_safety_wit_14; intros; entailer!.
  - unfold bit_count_state_116 in H3.
    destruct H3 as [Hx [Hn [Hb _]]].
    destruct Hb as [Hb1 Hb2]; destruct Hn as [Hn1 Hn2].
    cut (0 <= b + n % 2). {
      cut (-2147483648 <= 0). { intros Hneg Hnonneg. exact (Z.le_trans _ 0 _ Hneg Hnonneg). }
      cbv. discriminate.
    }
    apply Z.add_nonneg_nonneg; [exact Hb1 | apply Z.rem_nonneg; [discriminate | exact Hn1]].
  - unfold bit_count_state_116 in H3.
    destruct H3 as [Hx [Hn [Hb _]]].
    destruct Hb as [Hb1 Hb2]; destruct Hn as [Hn1 Hn2].
    pose proof (Z.rem_bound_pos n 2 Hn1 (eq_refl _)) as [_ Hrem].
    cut (n % 2 <= 1). {
      intros Hremle.
      cut (b + n % 2 <= 31 + 1). {
        cut (31 + 1 <= 2147483647). { intros H32 Hsum. exact (Z.le_trans _ (31+1) _ Hsum H32). }
        cbv. discriminate.
      }
      apply Z.add_le_mono; auto.
    }
    apply Z.lt_succ_r. change (2%Z) with (Z.succ 1) in Hrem. exact Hrem.
Qed.

Lemma proof_of_p116_sort_array_safety_wit_44 : p116_sort_array_safety_wit_44.
Proof.
  unfold p116_sort_array_safety_wit_44.
  intros.
  Intros.
  sep_apply IntArray.full_Zlength.
  sep_apply IntArray.full_length_range.
  entailer!.
  - unfold sort_inner_state_116 in H2.
    destruct H2 as [Hi [Hj [Hlen_out [Hlen_scores [Hout Hscores]]]]].
    cut (0 <= i + 1). {
      cut (-2147483648 <= 0). { intros Hneg Hpos. exact (Z.le_trans _ 0 _ Hneg Hpos). }
      cbv. discriminate.
    }
    apply Z.add_nonneg_nonneg; [apply Hi | cbv; discriminate].
  - unfold sort_inner_state_116 in H2.
    destruct H2 as [Hi [Hj [Hlen_out [Hlen_scores [Hout Hscores]]]]].
    assert (Harr_le: arr_size <= 2147483647). {
      destruct H6 as [H6a H6b].
      rewrite sizeof_int in H6b.
      assert (Hmax: Int.max_unsigned + 1 <= 2147483647 * 4). { cbv. discriminate. }
      assert (Htmp: arr_size * 4 <= 2147483647 * 4) by (apply Z.le_trans with (Int.max_unsigned + 1); auto).
      assert (Hpos: 0 < 4). { cbv. reflexivity. }
      apply <- (Z.mul_le_mono_pos_r arr_size 2147483647 4 Hpos) in Htmp.
      exact Htmp.
    }
    cut (i + 1 <= arr_size). {
      intros Hle. exact (Z.le_trans _ arr_size _ Hle Harr_le).
    }
    assert (Hlen_eq: Zlength input_l = arr_size). {
      rewrite H5 in Hlen_out. symmetry. exact Hlen_out.
    }
    rewrite Hlen_eq in Hi.
    destruct Hi as [Hi1 Hi2].
    apply Z.lt_succ_r.
    apply Z.add_lt_mono_r. exact Hi2.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_1 : p116_sort_array_entail_wit_1.
Proof. unfold p116_sort_array_entail_wit_1; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_2 : p116_sort_array_entail_wit_2.
Proof. unfold p116_sort_array_entail_wit_2; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_3 : p116_sort_array_entail_wit_3.
Proof. unfold p116_sort_array_entail_wit_3; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_4 : p116_sort_array_entail_wit_4.
Proof. unfold p116_sort_array_entail_wit_4; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_5 : p116_sort_array_entail_wit_5.
Proof. unfold p116_sort_array_entail_wit_5; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_6 : p116_sort_array_entail_wit_6.
Proof. unfold p116_sort_array_entail_wit_6; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_7 : p116_sort_array_entail_wit_7.
Proof. unfold p116_sort_array_entail_wit_7; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_8 : p116_sort_array_entail_wit_8.
Proof. unfold p116_sort_array_entail_wit_8; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_9 : p116_sort_array_entail_wit_9.
Proof. unfold p116_sort_array_entail_wit_9; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_10_1 : p116_sort_array_entail_wit_10_1.
Proof. unfold p116_sort_array_entail_wit_10_1; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_10_2 : p116_sort_array_entail_wit_10_2.
Proof. unfold p116_sort_array_entail_wit_10_2; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_10_3 : p116_sort_array_entail_wit_10_3.
Proof. unfold p116_sort_array_entail_wit_10_3; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_entail_wit_10_4 : p116_sort_array_entail_wit_10_4.
Proof. unfold p116_sort_array_entail_wit_10_4; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_return_wit_1 : p116_sort_array_return_wit_1.
Proof. unfold p116_sort_array_return_wit_1; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_partial_solve_wit_5_pure : p116_sort_array_partial_solve_wit_5_pure.
Proof. unfold p116_sort_array_partial_solve_wit_5_pure; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_partial_solve_wit_7_pure : p116_sort_array_partial_solve_wit_7_pure.
Proof. unfold p116_sort_array_partial_solve_wit_7_pure; intros; entailer!. Qed.

Lemma proof_of_p116_sort_array_partial_solve_wit_31_pure : p116_sort_array_partial_solve_wit_31_pure.
Proof. unfold p116_sort_array_partial_solve_wit_31_pure; intros; entailer!. Qed. 

