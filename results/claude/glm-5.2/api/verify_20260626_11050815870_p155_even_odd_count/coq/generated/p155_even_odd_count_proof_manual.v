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
From SimpleC.EE.CAV.verify_20260626_11050815870_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p155_even_odd_count.
Local Open Scope sac.
Import ListNotations.

(* === abs return witnesses === *)

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre. repeat (split_pure_spatial || split_pures).
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax.
    dump_pre_spatial. unfold Zabs. change (x_pre = Z.abs x_pre). symmetry. apply Z.abs_eq. lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre. repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax.
    dump_pre_spatial. unfold Zabs. change (- x_pre = Z.abs x_pre). symmetry. apply Z.abs_neq. lia.
Qed.

(* === Safety witnesses === *)

Lemma proof_of_p155_even_odd_count_safety_wit_12 : p155_even_odd_count_safety_wit_12.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    unfold digit_count_state in *.
    destruct H8 as [Ha [Hb [Hc [fuel [Hfuel [Hcount Hbound]]]]]].
    assert (Hfp : (1 <= fuel)%nat) by (destruct fuel as [|f']; destruct Hfuel as [Hz|Hlt]; lia).
    assert (Hwa : Z.abs w = w) by (apply Z.abs_eq; lia).
    assert (Hlen : 1 <= Zlength (c_digits_fuel fuel w)).
    { destruct fuel as [|f']. exfalso. lia.
      assert (Hs : c_digits_fuel (S f') w = if Z.eqb (Z.abs w) 0 then nil else Z.rem (Z.abs w) 10 :: c_digits_fuel f' (Z.quot (Z.abs w) 10)) by reflexivity.
      rewrite Hs, Hwa. destruct (Z.eqb w 0) eqn:E. apply Z.eqb_eq in E. lia.
      rewrite Zlength_cons. assert (0 <= Zlength (c_digits_fuel f' (Z.quot w 10))) by apply Zlength_nonneg. lia. }
    unfold Zabs in *. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p155_even_odd_count_safety_wit_14 : p155_even_odd_count_safety_wit_14.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    unfold digit_count_state in *.
    destruct H8 as [Ha [Hb [Hc [fuel [Hfuel [Hcount Hbound]]]]]].
    assert (Hfp : (1 <= fuel)%nat) by (destruct fuel as [|f']; destruct Hfuel as [Hz|Hlt]; lia).
    assert (Hwa : Z.abs w = w) by (apply Z.abs_eq; lia).
    assert (Hlen : 1 <= Zlength (c_digits_fuel fuel w)).
    { destruct fuel as [|f']. exfalso. lia.
      assert (Hs : c_digits_fuel (S f') w = if Z.eqb (Z.abs w) 0 then nil else Z.rem (Z.abs w) 10 :: c_digits_fuel f' (Z.quot (Z.abs w) 10)) by reflexivity.
      rewrite Hs, Hwa. destruct (Z.eqb w 0) eqn:E. apply Z.eqb_eq in E. lia.
      rewrite Zlength_cons. assert (0 <= Zlength (c_digits_fuel f' (Z.quot w 10))) by apply Zlength_nonneg. lia. }
    unfold Zabs in *. lia.
  - dump_pre_spatial. lia.
Qed.

(* === Initialization: w=0 case === *)

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process. repeat (split_pure_spatial || split_pures).
  - entailer!.
  - dump_pre_spatial. unfold Zabs in *. assumption.
  - dump_pre_spatial. unfold Zabs in *. assert (0 <= Z.abs num_pre) by apply Z.abs_nonneg. lia.
  - dump_pre_spatial. unfold Zabs in *. lia.
  - dump_pre_spatial. unfold Zabs in *. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial.
    unfold Zabs in *.
    unfold digit_count_state.
    split; [lia |]. split; [lia |]. split; [lia |].
    exists 0%nat. split; [left; assumption |]. split.
    + assert (HZabs : Z.abs num_pre = 0) by lia.
      unfold count_result_c, c_digits. rewrite HZabs. simpl. reflexivity.
    + simpl. lia.
Qed.

(* === Initialization: w>0 case === *)

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  pre_process. repeat (split_pure_spatial || split_pures).
  - entailer!.
  - dump_pre_spatial. unfold Zabs in *. assumption.
  - dump_pre_spatial. unfold Zabs in *. assert (0 <= Z.abs num_pre) by apply Z.abs_nonneg. lia.
  - dump_pre_spatial. unfold Zabs in *. lia.
  - dump_pre_spatial. unfold Zabs in *. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial.
    unfold Zabs in *.
    unfold digit_count_state.
    split; [lia |]. split; [lia |]. split; [lia |].
    exists (Z.to_nat retval + 1)%nat. split.
    + right. rewrite Nat2Z.inj_add. rewrite Z2Nat.id by lia. lia.
    + split.
      * assert (Habs' : Z.abs num_pre = retval) by lia.
        unfold count_result_c, c_digits. rewrite Habs'.
        destruct (Z.eqb retval 0) eqn:E.
        exfalso. apply Z.eqb_eq in E. lia. reflexivity.
      * assert (Habs' : Z.abs num_pre = retval) by lia.
        assert (Hge : 0 <= retval) by lia.
        assert (Hfl : forall (n : nat) (z : Z), 0 <= z -> Zlength (c_digits_fuel n z) <= Z.of_nat n).
        { assert (Hnn : forall m : nat, 0 <= Z.of_nat m).
          { intros m. induction m as [|m' IHm]. simpl. lia. simpl. lia. }
          induction n as [|n' IH]; intros z Hz.
          - replace (c_digits_fuel 0 z) with (@nil Z) by reflexivity. rewrite Zlength_nil. apply Hnn.
          - destruct (Z.eq_dec (Z.abs z) 0) as [Heq | Hneq].
            + assert (Heqb : Z.eqb (Z.abs z) 0 = true) by (rewrite Z.eqb_eq; exact Heq).
              assert (Hs : c_digits_fuel (S n') z = @nil Z).
              { replace (c_digits_fuel (S n') z) with (if Z.eqb (Z.abs z) 0 then nil else Z.rem (Z.abs z) 10 :: c_digits_fuel n' (Z.quot (Z.abs z) 10)) by reflexivity.
                rewrite Heqb. reflexivity. }
              rewrite Hs, Zlength_nil. apply Hnn.
            + assert (Heqb : Z.eqb (Z.abs z) 0 = false) by (rewrite Z.eqb_neq; exact Hneq).
              assert (Hs : c_digits_fuel (S n') z = Z.rem (Z.abs z) 10 :: c_digits_fuel n' (Z.quot (Z.abs z) 10)).
              { replace (c_digits_fuel (S n') z) with (if Z.eqb (Z.abs z) 0 then nil else Z.rem (Z.abs z) 10 :: c_digits_fuel n' (Z.quot (Z.abs z) 10)) by reflexivity.
                rewrite Heqb. reflexivity. }
              rewrite Hs, Zlength_cons.
              assert (Hzq : 0 <= Z.quot (Z.abs z) 10) by lia.
              pose proof (IH _ Hzq) as IH0.
              pose proof (Nat2Z.inj_succ n') as Hsucc.
              apply Z.le_trans with (m := Z.of_nat n' + 1).
              + lia.
              + lia. }
        rewrite Nat2Z.inj_add. rewrite Z2Nat.id by lia. apply Hfl. lia.
Qed.

(* === Preservation: odd digit === *)

Lemma proof_of_p155_even_odd_count_entail_wit_3_1 : p155_even_odd_count_entail_wit_3_1.
Proof.
  pre_process. repeat (split_pure_spatial || split_pures).
  - entailer!.
  - dump_pre_spatial. assert (0 <= w) by lia. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. unfold Zabs in *. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assert (0 <= w) by lia. generalize (Z.rem w 10). lia.
  - dump_pre_spatial. assert (0 <= w) by lia. assert (0 < 10) by lia. destruct (Z.rem w 10); lia.
  - dump_pre_spatial.
    unfold digit_count_state in *.
    destruct H9 as [Hw0' [Hn2' [Hn1' [fuel [Hfuel [Hcount Hbound]]]]]].
    unfold digit_count_state.
    split; [assert (0 <= w) by lia; assert (0 <= Z.quot w 10) by lia; lia |].
    split; [lia |]. split; [lia |].
    destruct fuel as [|f'].
    { destruct Hfuel as [Hz|Hlt]. lia. lia. }
    exists f'. assert (Hwa : Z.abs w = w) by (apply Z.abs_eq; lia).
    assert (Hwq : Z.quot w 10 = w / 10) by lia.
    split.
    { destruct (Z.eqb (Z.quot w 10) 0) eqn:E.
      left. apply Z.eqb_eq in E. assert (Z.quot w 10 = 0) by exact E. assert (w / 10 = 0) by lia. exact H1.
      right. assert (Hf : Z.of_nat (S f') = Z.of_nat f' + 1) by lia.
      assert (Hwlt : w < Z.of_nat f' + 1) by (rewrite <- Hf; destruct Hfuel as [Hz|Hlt]; [lia | exact Hlt]).
      rewrite <- Hf in Hwlt. assert (w <= Z.of_nat f') by lia.
      assert (Hwdiv : w / 10 < w).
      { assert (w / 10 * 10 <= w) by (assert (0 <= w / 10) by lia; assert (w = w / 10 * 10 + w mod 10) by (apply Z.div_mod; lia); assert (0 <= w mod 10) by (apply Z.mod_pos_bound; lia); nia). assert (w > 0) by lia. nia. }
      assert (Z.quot w 10 = w / 10) by lia. assert (w / 10 < Z.of_nat f') by lia.
      assert (Z.quot w 10 < Z.of_nat f') by lia. exact H2. }
    split.
    { assert (Hs : c_digits_fuel (S f') w = if Z.eqb (Z.abs w) 0 then nil else Z.rem (Z.abs w) 10 :: c_digits_fuel f' (Z.quot (Z.abs w) 10)) by reflexivity.
      rewrite Hs, Hwa, Hwq in Hcount. simpl in Hcount.
      assert (Hodd' : Z.eqb (Z.rem (Z.rem w 10) 2) 1 = true).
      { assert (Hr : Z.rem w 10 = w mod 10) by lia. assert (Hr2 : Z.rem (w mod 10) 2 = (w mod 10) mod 2) by lia.
        rewrite Hr, Hr2 in H. exact H. }
      rewrite Hodd' in Hcount. exact Hcount. }
    { assert (Hs : c_digits_fuel (S f') w = if Z.eqb (Z.abs w) 0 then nil else Z.rem (Z.abs w) 10 :: c_digits_fuel f' (Z.quot (Z.abs w) 10)) by reflexivity.
      rewrite Hs, Hwa, Hwq in Hbound. simpl in Hbound. lia. }
Qed.

(* === Preservation: even digit === *)

Lemma proof_of_p155_even_odd_count_entail_wit_3_2 : p155_even_odd_count_entail_wit_3_2.
Proof.
  pre_process. repeat (split_pure_spatial || split_pures).
  - entailer!.
  - dump_pre_spatial. assert (0 <= w) by lia. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. unfold Zabs in *. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assert (0 <= w) by lia. generalize (Z.rem w 10). lia.
  - dump_pre_spatial. assert (0 <= w) by lia. assert (0 < 10) by lia. destruct (Z.rem w 10); lia.
  - dump_pre_spatial.
    unfold digit_count_state in *.
    destruct H9 as [Hw0' [Hn2' [Hn1' [fuel [Hfuel [Hcount Hbound]]]]]].
    unfold digit_count_state.
    split; [assert (0 <= w) by lia; assert (0 <= Z.quot w 10) by lia; lia |].
    split; [lia |]. split; [lia |].
    destruct fuel as [|f'].
    { destruct Hfuel as [Hz|Hlt]. lia. lia. }
    exists f'. assert (Hwa : Z.abs w = w) by (apply Z.abs_eq; lia).
    assert (Hwq : Z.quot w 10 = w / 10) by lia.
    split.
    { destruct (Z.eqb (Z.quot w 10) 0) eqn:E.
      left. apply Z.eqb_eq in E. assert (Z.quot w 10 = 0) by exact E. assert (w / 10 = 0) by lia. exact H1.
      right. assert (Hf : Z.of_nat (S f') = Z.of_nat f' + 1) by lia.
      assert (Hwlt : w < Z.of_nat f' + 1) by (rewrite <- Hf; destruct Hfuel as [Hz|Hlt]; [lia | exact Hlt]).
      rewrite <- Hf in Hwlt. assert (w <= Z.of_nat f') by lia.
      assert (Hwdiv : w / 10 < w).
      { assert (w / 10 * 10 <= w) by (assert (0 <= w / 10) by lia; assert (w = w / 10 * 10 + w mod 10) by (apply Z.div_mod; lia); assert (0 <= w mod 10) by (apply Z.mod_pos_bound; lia); nia). assert (w > 0) by lia. nia. }
      assert (Z.quot w 10 = w / 10) by lia. assert (w / 10 < Z.of_nat f') by lia.
      assert (Z.quot w 10 < Z.of_nat f') by lia. exact H2. }
    split.
    { assert (Hs : c_digits_fuel (S f') w = if Z.eqb (Z.abs w) 0 then nil else Z.rem (Z.abs w) 10 :: c_digits_fuel f' (Z.quot (Z.abs w) 10)) by reflexivity.
      rewrite Hs, Hwa, Hwq in Hcount. simpl in Hcount.
      assert (Heven' : Z.eqb (Z.rem (Z.rem w 10) 2) 1 = false).
      { assert (Hr : Z.rem w 10 = w mod 10) by lia. assert (Hr2 : Z.rem (w mod 10) 2 = (w mod 10) mod 2) by lia.
        rewrite Hr, Hr2 in H. exact H. }
      rewrite Heven' in Hcount. exact Hcount. }
    { assert (Hs : c_digits_fuel (S f') w = if Z.eqb (Z.abs w) 0 then nil else Z.rem (Z.abs w) 10 :: c_digits_fuel f' (Z.quot (Z.abs w) 10)) by reflexivity.
      rewrite Hs, Hwa, Hwq in Hbound. simpl in Hbound. lia. }
Qed.

(* === Post-loop: connect to spec === *)

Lemma proof_of_p155_even_odd_count_entail_wit_4 : p155_even_odd_count_entail_wit_4.
Proof.
  pre_process. repeat (split_pure_spatial || split_pures).
  - entailer!.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. unfold Zabs in *. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial.
    unfold digit_count_state in *.
    destruct H8 as [Hw0' [Hn2' [Hn1' [fuel [Hfuel [Hcount Hbound]]]]]].
    unfold digit_count_state.
    split; [lia |]. split; [lia |]. split; [lia |].
    exists fuel. split; [left; reflexivity |]. split.
    + simpl. exact Hcount.
    + simpl. lia.
  - dump_pre_spatial.
    unfold problem_155_spec.
    exists (Z.to_nat n2), (Z.to_nat n1). split.
    + assert (Hn2' : 0 <= n2) by lia. assert (Hn1' : 0 <= n1) by lia.
      rewrite Z2Nat.id by exact Hn2'. rewrite Z2Nat.id by exact Hn1'. reflexivity.
    + unfold digit_count_state in *.
      destruct H8 as [Hw0' [Hn2' [Hn1' [fuel [Hfuel [Hcount Hbound]]]]]].
      simpl in Hcount.
      assert (Hmain : count_result_c num_pre = (Z.of_nat (fst (even_odd_count_impl num_pre)), Z.of_nat (snd (even_odd_count_impl num_pre)))).
      { unfold count_result_c, even_odd_count_impl.
        assert (Hdg : c_digits num_pre = to_digits num_pre).
        { unfold c_digits, to_digits. destruct (Z.eqb (Z.abs num_pre) 0). reflexivity. reflexivity. }
        rewrite Hdg.
        assert (Hcv : forall (l : list Z) (e o : nat),
          count_digits_c l (Z.of_nat e) (Z.of_nat o) = (Z.of_nat (fst (count_digits_acc l (e, o))), Z.of_nat (snd (count_digits_acc l (e, o))))).
        { induction l as [|hd rest IH]; intros e o.
          - simpl. reflexivity.
          - simpl. destruct (Z.eqb (Z.rem hd 2) 1) eqn:E.
            + assert (Z.even hd = false).
              { destruct (Z.even hd) eqn:Ev. apply Z.even_spec in Ev.
                assert (Z.rem hd 2 = hd mod 2) by lia. rewrite H1 in E. lia. reflexivity. }
              rewrite IH. simpl. rewrite Nat2Z.inj_succ. reflexivity.
            + assert (Z.even hd = true).
              { destruct (Z.even hd) eqn:Ev. reflexivity.
                apply Z.even_spec in Ev. assert (Z.rem hd 2 = hd mod 2) by lia.
                rewrite H1 in E. assert (0 <= hd mod 2 < 2) by (assert (0 < 2) by lia; destruct (hd mod 2); lia). lia. }
              rewrite H1. simpl. rewrite IH. simpl. rewrite Nat2Z.inj_succ. reflexivity. }
        apply Hcv. }
      rewrite Hmain in Hcount. rewrite <- Hcount.
      assert (Hn2' : 0 <= n2) by lia. assert (Hn1' : 0 <= n1) by lia.
      rewrite Z2Nat.id by exact Hn2'. rewrite Z2Nat.id by exact Hn1'. reflexivity.
Qed.

(* === Return witness === *)

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  pre_process.
  Exists (cons n2 (cons n1 nil)). Exists 2. Exists retval_2.
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    sep_apply_r_atomic (IntArray.full_unfold retval_2 2 (n1 :: nil) n2).
    cancel (IntArray.storeA retval_2 0 n2).
    sep_apply_r_atomic (IntArray.seg_unfold retval_2 1 2 nil n1).
    cancel (IntArray.storeA retval_2 1 n1).
    simpl. entailer!.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. simpl. rewrite Zlength_cons, Zlength_cons, Zlength_nil. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. simpl. rewrite Zlength_cons, Zlength_cons, Zlength_nil. reflexivity.
Qed.
