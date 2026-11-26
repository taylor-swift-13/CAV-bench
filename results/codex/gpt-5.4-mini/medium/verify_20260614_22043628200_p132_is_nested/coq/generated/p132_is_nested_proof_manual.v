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
From SimpleC.EE.CAV.verify_20260614_22043628200_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
Local Open Scope sac.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel ((&( "n" )) # Int |-> len).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial.
      unfold subseq_state_prefix, subseq_state_list.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen' : Zlength l = len).
  { rewrite Zlength_app_cons in Hlen.
    lia.
  }
  assert (Hchar : Znth i l 0 = 91).
  { assert (Hi : 0 <= i < Zlength l) by (rewrite Hlen'; lia).
    assert (Htmp : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    { apply app_Znth1; exact Hi. }
    transitivity (Znth i (l ++ 0 :: nil) 0); [symmetry; exact Htmp | exact H].
  }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial.
      assert (Happ : forall (s : Z) (l1 l2 : list Z),
                 subseq_state_list s (l1 ++ l2) =
                 subseq_state_list (subseq_state_list s l1) l2).
      { intros s l1 l2.
        revert s.
        induction l1 as [|a l1 IH]; intros s; cbn.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      { assert (Hlen_nat : Z.of_nat (length l) = len).
        { rewrite <- Zlength_correct.
          exact Hlen'.
        }
        assert (HiZ : i < Z.of_nat (length l)).
        { rewrite Hlen_nat.
          exact H1.
        }
        assert (Hiff : i < Z.of_nat (length l) <-> (Z.to_nat i < length l)%nat).
        { pose proof (Z2Nat.inj_lt i (Z.of_nat (length l)) H2 (Nat2Z.is_nonneg (length l))) as Htmp.
          rewrite Nat2Z.id in Htmp.
          exact Htmp.
        }
        exact (proj1 Hiff HiZ).
      }
      assert (Hnth : nth_error l (Z.to_nat i) = Some (Znth i l 0)).
      { apply nth_error_nth'.
        exact Hi_nat.
      }
      set (a := Znth i l 0).
      pose proof (@nth_error_split Z l (Z.to_nat i) a Hnth) as Hsplit.
      destruct Hsplit as [l1 [l2 [Hl Hlen_l1]]].
      assert (Ha : a = 91).
      { unfold a in Hchar.
        exact Hchar.
      }
      assert (Hupd : subseq_state_prefix (i + 1) l =
                     subseq_step state a).
      { unfold subseq_state_prefix.
        rewrite Hl.
        replace (Z.to_nat (i + 1)) with (length l1 + 1)%nat by
          (rewrite Z2Nat.inj_add by lia; cbn; rewrite Hlen_l1; lia).
        rewrite firstn_app_2 with (l1 := l1) (l2 := a :: l2) (n := 1%nat).
        cbn.
        rewrite Happ.
        cbn.
        assert (Hstate : state = subseq_state_list 0 l1).
        { assert (Hpref : firstn (Datatypes.length l1) (l1 ++ a :: l2) = l1).
          { replace (Datatypes.length l1) with (Datatypes.length l1 + 0)%nat by lia.
            rewrite firstn_app_2 with (l1 := l1) (l2 := a :: l2) (n := 0%nat).
            cbn.
            rewrite app_nil_r.
            reflexivity.
          }
          rewrite Hl in H7.
          unfold subseq_state_prefix in H7.
          rewrite <- Hlen_l1 in H7.
          rewrite Hpref in H7.
          exact H7.
        }
        rewrite Hstate.
        reflexivity.
      }
      rewrite Hupd.
      rewrite H0.
      cbn.
      rewrite Ha.
      reflexivity.
Qed.
