Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260616_00183811599_p094_skjkasdkd Require Import p094_skjkasdkd_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p094_skjkasdkd.
Local Open Scope sac.

Lemma proof_of_p094_skjkasdkd_safety_wit_6 : p094_skjkasdkd_safety_wit_6.
Proof.
  pre_process.
  unfold prime_scan_state in H7.
  entailer!.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_6 : p094_skjkasdkd_entail_wit_6.
Proof.
  pre_process.
  Exists largest0_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      unfold digit_sum_state in H4 |- *.
      destruct H4 as [Horig [fuel [Hcur [Hsum [Hbound [Hle Heq]]]]]].
      split; [exact Horig|].
      destruct fuel as [| fuel'].
      * simpl in Hbound. lia.
      * exists fuel'.
        assert (Hquot_nonneg : 0 <= largest ÷ 10).
        { apply Z.quot_pos; lia. }
        assert (Hmod_nonneg : 0 <= largest mod 10).
        { apply Z.mod_pos_bound; lia. }
        rewrite Nat2Z.inj_succ in Hbound.
        rewrite Z.pow_succ_r in Hbound by lia.
        assert (Hlt_quot : largest ÷ 10 < 10 ^ Z.of_nat fuel').
        {
          apply Z.quot_lt_upper_bound; lia.
        }
        cbn [sum_digits_fuel] in Hle, Heq.
        destruct (Z.leb largest 0) eqn:Hleb.
        { apply Z.leb_le in Hleb. lia. }
        assert (Hquot_div : largest ÷ 10 = largest / 10).
        { apply Z.quot_div_nonneg; lia. }
        assert (Hrem_mod : Z.rem largest 10 = largest mod 10).
        { apply Z.rem_mod_nonneg; lia. }
        rewrite <- Hquot_div in Hle, Heq.
        simpl in Hle, Heq.
        repeat split.
        -- exact Hquot_nonneg.
        -- change (0 <= sum + Z.rem largest 10).
           rewrite Hrem_mod.
           apply Z.add_nonneg_nonneg; [exact Hsum | exact Hmod_nonneg].
        -- exact Hlt_quot.
        -- change (sum + Z.rem largest 10 + sum_digits_fuel (largest ÷ 10) fuel' <= 100).
           rewrite Hrem_mod.
           ring_simplify.
           ring_simplify in Hle.
           exact Hle.
        -- change (sum + Z.rem largest 10 + sum_digits_fuel (largest ÷ 10) fuel' =
                   sum_digits_fuel largest0_2 (Z.to_nat largest0_2)).
           rewrite Hrem_mod.
           ring_simplify.
           ring_simplify in Heq.
           exact Heq.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_7 : p094_skjkasdkd_safety_wit_7.
Proof.
  pre_process.
  unfold prime_scan_state in H8.
  entailer!.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Proof.
  pre_process.
  unfold prime_scan_state in H9.
  entailer!.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_11 : p094_skjkasdkd_safety_wit_11.
Proof.
  pre_process.
  unfold prime_scan_state in H9.
  entailer!.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. simpl. rewrite sublist_same by lia. reflexivity.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold largest_prime_prefix.
      split; [lia|].
      split; [lia|].
      left; split.
      * reflexivity.
      * intros k Hk. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prime_scan_state.
      repeat split; try lia.
      * intros _. intros d Hd. lia.
      * intros Hfalse. lia.
Qed.
