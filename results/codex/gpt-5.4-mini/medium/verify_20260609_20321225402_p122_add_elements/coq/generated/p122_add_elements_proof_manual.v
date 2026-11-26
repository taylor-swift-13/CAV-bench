Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260609_20321225402_p122_add_elements Require Import p122_add_elements_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p122_add_elements_safety_wit_6 : p122_add_elements_safety_wit_6.
Proof.
  intros k_pre arr_size_pre arr_pre lv s i.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  clear Hheap.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  subst.
  repeat match goal with
  | H : ?x = sum_two_digit_upto _ _ |- _ => rewrite H in *
  | H : sum_two_digit_int_range _ _ |- _ =>
      pose proof (H i ltac:(lia) ltac:(lia)) as Hrange
  end.
  destruct Hrange as [Hrange_low Hrange_high].
  split; lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_1 : p122_add_elements_entail_wit_1.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_1 : p122_add_elements_entail_wit_2_1.
Proof.
  pre_process_default.
  subst s.
  assert (Hstep : sum_two_digit_upto i lv + Znth i lv 0 = sum_two_digit_upto (i + 1) lv).
  { unfold sum_two_digit_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    assert (Hc1 : Z.leb (-99) (Znth i lv 0) = true) by (apply Z.leb_le; lia).
    assert (Hc2 : Z.leb (Znth i lv 0) 99 = true) by (apply Z.leb_le; lia).
    rewrite Hc1, Hc2.
    reflexivity.
  }
  entailer!.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Proof.
  pre_process_default.
  subst s.
  assert (Hstep : sum_two_digit_upto i lv = sum_two_digit_upto (i + 1) lv).
  { unfold sum_two_digit_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    assert (Hc1 : Z.leb (-99) (Znth i lv 0) = false) by (apply Z.leb_gt; lia).
    rewrite Hc1.
    rewrite Bool.andb_false_l.
    reflexivity.
  }
  entailer!.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Proof.
  pre_process_default.
  subst s.
  assert (Hstep : sum_two_digit_upto i lv = sum_two_digit_upto (i + 1) lv).
  { unfold sum_two_digit_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    assert (Hc1 : Z.leb (Znth i lv 0) 99 = false) by (apply Z.leb_gt; lia).
    rewrite Hc1.
    rewrite Bool.andb_false_r.
    reflexivity.
  }
  entailer!.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process_default.
  subst s.
  assert (Hspec :
            forall n : nat,
              Z.of_nat n <= Zlength lv ->
              sum_two_digit_upto_nat n lv =
              fold_left Z.add (filter is_at_most_two_digits (sublist 0 (Z.of_nat n) lv)) 0).
  {
    induction n as [|n IH]; intros Hlen.
    - simpl. reflexivity.
    - simpl.
      assert (Hlen' : Z.of_nat n <= Zlength lv) by lia.
      rewrite IH by exact Hlen'.
      set (x := Znth (Z.of_nat n) lv 0).
      assert (Hsub : sublist 0 (Z.of_nat (S n)) lv = sublist 0 (Z.of_nat n) lv ++ cons x nil).
      { subst x.
        rewrite (sublist_one_ele' (Z.of_nat n) lv) by lia.
        reflexivity.
      }
      rewrite Hsub.
      rewrite filter_app.
      simpl.
      destruct (Z.leb (-99) x && Z.leb x 99)%bool eqn:Hcond.
      + assert (Hkeep : is_at_most_two_digits x = true).
        { subst x.
          unfold is_at_most_two_digits.
          apply Bool.andb_true_iff.
          split; apply Z.ltb_lt; lia.
        }
        rewrite Hkeep.
        rewrite fold_left_app.
        simpl.
        rewrite IH by exact Hlen'.
        reflexivity.
      + assert (Hdrop : is_at_most_two_digits x = false).
        { subst x.
          destruct (is_at_most_two_digits x) eqn:Hkeep.
          - exfalso.
            assert (Hcond_true : (Z.leb (-99) x && Z.leb x 99)%bool = true).
            { apply Bool.andb_true_iff.
              subst x.
              unfold is_at_most_two_digits in Hkeep.
              apply Bool.andb_true_iff in Hkeep as [Hlt1 Hlt2].
              apply Z.ltb_lt in Hlt1.
              apply Z.ltb_lt in Hlt2.
              split; apply Z.leb_le; lia.
            }
            rewrite Hcond_true in Hcond.
            discriminate.
          - reflexivity.
        }
        rewrite Hdrop.
        rewrite fold_left_app.
        simpl.
        rewrite IH by exact Hlen'.
        reflexivity.
  }
  pose proof (Hspec (Z.to_nat k_pre) ltac:(lia)) as Hfold.
  unfold problem_122_spec.
  rewrite Hfold.
  reflexivity.
Qed.
