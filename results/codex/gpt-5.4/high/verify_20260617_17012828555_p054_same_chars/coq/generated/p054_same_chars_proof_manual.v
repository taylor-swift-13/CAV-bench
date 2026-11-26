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
From SimpleC.EE.CAV.verify_20260617_17012828555_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  - subst retval retval_2.
    cancel ((( &( "len0" ) )) # Int |-> n0).
    cancel ((( &( "len1" ) )) # Int |-> n1).
  - unfold same_chars_prefix.
    intros k Hk.
    exfalso; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  unfold same_chars_prefix in *.
  entailer!.
  intros k Hk.
  destruct (Z.eq_dec k i) as [-> | Hneq].
  - match goal with
    | Hchar : char_in (Znth i (?l ++ ?tail) 0) l1,
      Hlen : Zlength l0 = n0 |- _ =>
        rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
        exact Hchar
    end.
  - match goal with
    | Hprefix : forall k : Z, 0 <= k < i -> char_in (Znth k l0 0) l1 |- _ =>
        apply Hprefix; lia
    end.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = Zlength l0) by lia.
  entailer!.
  - unfold same_chars_prefix.
    intros k Hk.
    exfalso; lia.
  - unfold same_chars_all in *.
    rewrite <- Hi.
    match goal with
    | Hprefix : same_chars_prefix i l0 l1 |- _ => exact Hprefix
    end.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  unfold same_chars_prefix in *.
  entailer!.
  intros k Hk.
  destruct (Z.eq_dec k i) as [-> | Hneq].
  - match goal with
    | Hchar : char_in (Znth i (?l ++ ?tail) 0) l0,
      Hlen : Zlength l1 = n1 |- _ =>
        rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
        exact Hchar
    end.
  - match goal with
    | Hprefix : forall k : Z, 0 <= k < i -> char_in (Znth k l1 0) l0 |- _ =>
        apply Hprefix; lia
    end.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process.
  match goal with
  | Hno : no_zero l0 |- _ =>
      unfold no_zero in Hno;
      destruct Hno as [Hlenpos Hforall]
  end.
  entailer!.
  - apply Hforall; lia.
  - apply Hforall; lia.
  - intros k Hk.
    apply Hforall; lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process.
  match goal with
  | Hno : no_zero l1 |- _ =>
      unfold no_zero in Hno;
      destruct Hno as [Hlenpos Hforall]
  end.
  entailer!.
  - apply Hforall; lia.
  - apply Hforall; lia.
  - intros k Hk.
    apply Hforall; lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_4_pure : p054_same_chars_partial_solve_wit_4_pure.
Proof.
  pre_process.
  match goal with
  | Hno : no_zero l1 |- _ =>
      unfold no_zero in Hno;
      destruct Hno as [Hlenpos Hforall]
  end.
  entailer!.
  - apply Hforall; lia.
  - apply Hforall; lia.
  - intros k Hk.
    apply Hforall; lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_6_pure : p054_same_chars_partial_solve_wit_6_pure.
Proof.
  pre_process.
  match goal with
  | Hno : no_zero l0 |- _ =>
      unfold no_zero in Hno;
      destruct Hno as [Hlenpos Hforall]
  end.
  entailer!.
  - apply Hforall; lia.
  - apply Hforall; lia.
  - intros k Hk.
    apply Hforall; lia.
Qed.

Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process.
  match goal with
  | Hno0 : no_zero l0, Hno1 : no_zero l1 |- _ =>
      unfold no_zero in Hno0;
      unfold no_zero in Hno1;
      destruct Hno0 as [Hlenpos0 Hforall0];
      destruct Hno1 as [Hlenpos1 Hforall1]
  end.
  assert (Hsame10 : same_chars_all l1 l0).
  { unfold same_chars_all in *.
    match goal with
    | Hprefix : same_chars_prefix i l1 l0 |- _ =>
        assert (Hi : i = Zlength l1) by lia;
        rewrite Hi in Hprefix;
        exact Hprefix
    end.
  }
  unfold problem_54_spec, bool_of.
  entailer!.
  - intros k Hk.
    apply Hforall1; lia.
  - intros k Hk.
    apply Hforall0; lia.
  - simpl.
    split.
    + intro Htrue.
      intros c.
      assert (Hsame01 : same_chars_all l0 l1).
      { match goal with
        | H : same_chars_all l0 l1 |- _ => exact H
        end.
      }
      assert (Hmap_list : forall l : list Z,
                list_ascii_of_string (string_of_list l) = map ascii_of l).
      { intro l.
        induction l as [|x xs IH]; simpl; [reflexivity | rewrite IH; reflexivity].
      }
      pose proof (Hmap_list l0) as Hmap0.
      pose proof (Hmap_list l1) as Hmap1.
      split; intro Hin.
      * rewrite Hmap0 in Hin.
        apply in_map_iff in Hin.
        destruct Hin as [z [Hzc HzIn]].
        rewrite Hmap1.
        apply in_map_iff.
        exists z.
        split; [exact Hzc |].
        unfold same_chars_all, same_chars_prefix, char_in in Hsame01.
        apply In_nth with (d := 0) in HzIn.
        destruct HzIn as [n [Hlen_n Hnth_n]].
        specialize (Hsame01 (Z.of_nat n)).
        assert (Hrange0 : 0 <= Z.of_nat n < Zlength l0).
        { rewrite Zlength_correct; lia. }
        specialize (Hsame01 Hrange0).
        unfold Znth in Hsame01.
        rewrite Nat2Z.id in Hsame01.
        rewrite Hnth_n in Hsame01.
        exact Hsame01.
      * rewrite Hmap1 in Hin.
        apply in_map_iff in Hin.
        destruct Hin as [z [Hzc HzIn]].
        rewrite Hmap0.
        apply in_map_iff.
        exists z.
        split; [exact Hzc |].
        unfold same_chars_all, same_chars_prefix, char_in in Hsame10.
        apply In_nth with (d := 0) in HzIn.
        destruct HzIn as [n [Hlen_n Hnth_n]].
        specialize (Hsame10 (Z.of_nat n)).
        assert (Hrange1 : 0 <= Z.of_nat n < Zlength l1).
        { rewrite Zlength_correct; lia. }
        specialize (Hsame10 Hrange1).
        unfold Znth in Hsame10.
        rewrite Nat2Z.id in Hsame10.
        rewrite Hnth_n in Hsame10.
        exact Hsame10.
    + intro Hall.
      reflexivity.
Qed.

Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process.
  match goal with
  | Hno0 : no_zero l0, Hno1 : no_zero l1 |- _ =>
      unfold no_zero in Hno0;
      unfold no_zero in Hno1;
      destruct Hno0 as [Hlenpos0 Hforall0];
      destruct Hno1 as [Hlenpos1 Hforall1]
  end.
  unfold problem_54_spec, bool_of.
  entailer!.
  - intros k Hk.
    apply Hforall1; lia.
  - intros k Hk.
    apply Hforall0; lia.
  - split.
    + discriminate.
    + intro Hall.
      assert (Hi_rng : 0 <= i < Zlength l1) by lia.
      assert (Har0 : ascii_range l0).
      { match goal with
        | Har : ascii_range l0 |- _ => exact Har
        end.
      }
      assert (Har1 : ascii_range l1).
      { match goal with
        | Har : ascii_range l1 |- _ => exact Har
        end.
      }
      assert (Hmap_list : forall l : list Z,
                list_ascii_of_string (string_of_list l) = map ascii_of l).
      { intro l.
        induction l as [|x xs IH]; simpl; [reflexivity | rewrite IH; reflexivity].
      }
      pose proof (Hmap_list l0) as Hmap0.
      pose proof (Hmap_list l1) as Hmap1.
      assert (HzIn1 : In (Znth i l1 0) l1).
      { unfold Znth.
        apply nth_In.
        rewrite Zlength_correct in Hi_rng.
        lia.
      }
      set (c := ascii_of (Znth i l1 0)).
      assert (Hin1 : In c (list_ascii_of_string (string_of_list l1))).
      { rewrite Hmap1.
        apply in_map.
        exact HzIn1.
      }
      specialize (Hall c).
      destruct Hall as [_ Hall10].
      specialize (Hall10 Hin1).
      rewrite Hmap0 in Hall10.
      apply in_map_iff in Hall10.
      destruct Hall10 as [z [Hzc HzIn0]].
      assert (Hzrange1 : 0 <= Znth i l1 0 < 256).
      { apply Har1; exact Hi_rng. }
      assert (Hzrange0 : 0 <= z < 256).
      { apply In_nth with (d := 0) in HzIn0;
        destruct HzIn0 as [n [Hlen_n Hnth_n]];
        specialize (Har0 (Z.of_nat n)).
        assert (Hrange0 : 0 <= Z.of_nat n < Zlength l0).
        { rewrite Zlength_correct; lia. }
        specialize (Har0 Hrange0).
        unfold Znth in Har0.
        rewrite Nat2Z.id in Har0.
        rewrite Hnth_n in Har0.
        exact Har0.
      }
      assert (z = Znth i l1 0).
      { assert (Hznat0 : (Z.to_nat z < 256)%nat).
        { change (Z.to_nat z < Z.to_nat 256)%nat.
          apply Z2Nat.inj_lt; lia.
        }
        assert (Hznat1 : (Z.to_nat (Znth i l1 0%Z) < 256)%nat).
        { change (Z.to_nat (Znth i l1 0%Z) < Z.to_nat 256)%nat.
          apply Z2Nat.inj_lt; lia.
        }
        unfold c, ascii_of in Hzc.
        apply (f_equal nat_of_ascii) in Hzc.
        rewrite (nat_ascii_embedding (Z.to_nat z) Hznat0) in Hzc.
        rewrite (nat_ascii_embedding (Z.to_nat (Znth i l1 0%Z)) Hznat1) in Hzc.
        apply (f_equal Z.of_nat) in Hzc.
        repeat rewrite Nat2Z.id in Hzc.
        lia.
      }
      subst z.
      exfalso.
      apply H1.
      unfold char_in.
      assert (Happ : Znth i (l1 ++ 0 :: nil) 0 = Znth i l1 0).
      { unfold Znth.
        rewrite app_nth1.
        - reflexivity.
        - rewrite Zlength_correct in Hi_rng.
          lia.
      }
      rewrite Happ.
      exact HzIn0.
Qed.

Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process.
  match goal with
  | Hno0 : no_zero l0, Hno1 : no_zero l1 |- _ =>
      unfold no_zero in Hno0;
      unfold no_zero in Hno1;
      destruct Hno0 as [Hlenpos0 Hforall0];
      destruct Hno1 as [Hlenpos1 Hforall1]
  end.
  unfold problem_54_spec, bool_of.
  entailer!.
  - intros k Hk.
    apply Hforall1; lia.
  - intros k Hk.
    apply Hforall0; lia.
  - split.
    + discriminate.
    + intro Hall.
      assert (Hi_rng : 0 <= i < Zlength l0) by lia.
      assert (Har0 : ascii_range l0).
      { match goal with
        | Har : ascii_range l0 |- _ => exact Har
        end.
      }
      assert (Har1 : ascii_range l1).
      { match goal with
        | Har : ascii_range l1 |- _ => exact Har
        end.
      }
      assert (Hmap_list : forall l : list Z,
                list_ascii_of_string (string_of_list l) = map ascii_of l).
      { intro l.
        induction l as [|x xs IH]; simpl; [reflexivity | rewrite IH; reflexivity].
      }
      pose proof (Hmap_list l0) as Hmap0.
      pose proof (Hmap_list l1) as Hmap1.
      assert (HzIn0 : In (Znth i l0 0) l0).
      { unfold Znth.
        apply nth_In.
        rewrite Zlength_correct in Hi_rng.
        lia.
      }
      set (c := ascii_of (Znth i l0 0)).
      assert (Hin0 : In c (list_ascii_of_string (string_of_list l0))).
      { rewrite Hmap0.
        apply in_map.
        exact HzIn0.
      }
      specialize (Hall c).
      destruct Hall as [Hall01 _].
      specialize (Hall01 Hin0).
      rewrite Hmap1 in Hall01.
      apply in_map_iff in Hall01.
      destruct Hall01 as [z [Hzc HzIn1]].
      assert (Hzrange0 : 0 <= Znth i l0 0 < 256).
      { apply Har0; exact Hi_rng. }
      assert (Hzrange1 : 0 <= z < 256).
      { apply In_nth with (d := 0) in HzIn1;
        destruct HzIn1 as [n [Hlen_n Hnth_n]];
        specialize (Har1 (Z.of_nat n)).
        assert (Hrange1 : 0 <= Z.of_nat n < Zlength l1).
        { rewrite Zlength_correct; lia. }
        specialize (Har1 Hrange1).
        unfold Znth in Har1.
        rewrite Nat2Z.id in Har1.
        rewrite Hnth_n in Har1.
        exact Har1.
      }
      assert (z = Znth i l0 0).
      { assert (Hznat1 : (Z.to_nat z < 256)%nat).
        { change (Z.to_nat z < Z.to_nat 256)%nat.
          apply Z2Nat.inj_lt; lia.
        }
        assert (Hznat0 : (Z.to_nat (Znth i l0 0%Z) < 256)%nat).
        { change (Z.to_nat (Znth i l0 0%Z) < Z.to_nat 256)%nat.
          apply Z2Nat.inj_lt; lia.
        }
        unfold c, ascii_of in Hzc.
        apply (f_equal nat_of_ascii) in Hzc.
        rewrite (nat_ascii_embedding (Z.to_nat z) Hznat1) in Hzc.
        rewrite (nat_ascii_embedding (Z.to_nat (Znth i l0 0%Z)) Hznat0) in Hzc.
        apply (f_equal Z.of_nat) in Hzc.
        repeat rewrite Nat2Z.id in Hzc.
        lia.
      }
      subst z.
      exfalso.
      apply H1.
      unfold char_in.
      assert (Happ : Znth i (l0 ++ 0 :: nil) 0 = Znth i l0 0).
      { unfold Znth.
        rewrite app_nth1.
        - reflexivity.
        - rewrite Zlength_correct in Hi_rng.
          lia.
      }
      rewrite Happ.
      exact HzIn1.
Qed.
