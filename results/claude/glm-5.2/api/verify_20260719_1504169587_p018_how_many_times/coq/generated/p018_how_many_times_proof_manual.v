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
From SimpleC.EE.CAV.verify_20260719_1504169587_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_safety_wit_19 : p018_how_many_times_safety_wit_19.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hcmu_bound : forall (fuel : nat), 0 <= count_matches_upto_nat fuel l sub /\ count_matches_upto_nat fuel l sub <= Z.of_nat fuel).
    { induction fuel as [|f IH].
      - cbn [count_matches_upto_nat]. lia.
      - cbn [count_matches_upto_nat]. rewrite Nat2Z.inj_succ.
        destruct (match_at_zb (Z.of_nat f) l sub); lia. }
    unfold count_matches_upto in *.
    specialize (Hcmu_bound (Z.to_nat i)).
    rewrite Z2Nat.id in Hcmu_bound by lia.
    lia.
  - dump_pre_spatial.
    assert (Hcmu_bound : forall (fuel : nat), 0 <= count_matches_upto_nat fuel l sub /\ count_matches_upto_nat fuel l sub <= Z.of_nat fuel).
    { induction fuel as [|f IH].
      - cbn [count_matches_upto_nat]. lia.
      - cbn [count_matches_upto_nat]. rewrite Nat2Z.inj_succ.
        destruct (match_at_zb (Z.of_nat f) l sub); lia. }
    unfold count_matches_upto in *.
    specialize (Hcmu_bound (Z.to_nat i)).
    rewrite Z2Nat.id in Hcmu_bound by lia.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  try subst retval; try subst retval_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    symmetry. unfold count_matches_upto. simpl. reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2 : p018_how_many_times_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    unfold match_progress, match_prefix, mismatch_prefix.
    split.
    - intros _ k [Hgek Hltk]. lia.
    - intros Hcontra. exfalso. lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    match goal with H : Znth (i + j) (app l (cons 0 nil)) 0 <> Znth j (app sub (cons 0 nil)) 0 |- _ =>
      match goal with
        Hzl : Zlength l = n, Hzs : Zlength sub = m |- _ =>
          rewrite (app_Znth1 l (cons 0 nil) (i + j)) in H by (rewrite Hzl; lia);
          rewrite (app_Znth1 sub (cons 0 nil) j) in H by (rewrite Hzs; lia)
      end
    end.
    unfold match_progress, match_prefix, mismatch_prefix.
    split.
    - intros Hc. exfalso. lia.
    - intros _. exists j. split; [lia | exact H].
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    match goal with H : Znth (i + j) (app l (cons 0 nil)) 0 = Znth j (app sub (cons 0 nil)) 0 |- _ =>
      match goal with
        Hzl : Zlength l = n, Hzs : Zlength sub = m |- _ =>
          rewrite (app_Znth1 l (cons 0 nil) (i + j)) in H by (rewrite Hzl; lia);
          rewrite (app_Znth1 sub (cons 0 nil) j) in H by (rewrite Hzs; lia)
      end
    end.
    unfold match_progress, match_prefix, mismatch_prefix in *.
    destruct H16 as [Hmp1 Hmp2].
    split.
    - intros Hok. apply Hmp1 in Hok.
      intros k [Hgek Hltk].
      destruct (Z.lt_dec k j) as [Hkj | Hkj].
      + apply Hok. split; assumption.
      + assert (Hkeq : k = j) by lia. subst k. exact H.
    - intros Hok. apply Hmp2 in Hok.
      destruct Hok as [k [Hkr Hkne]].
      exists k. split; [lia | exact Hkne].
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    match goal with
    | Hzl : Zlength l = n, Hzs : Zlength sub = m, Hout : out = count_matches_upto i l sub,
      Hmp : match_progress i j ok l sub, Hok : ok = 1 |- _ =>
      assert (Hjm : j = m) by lia;
      assert (Him : 0 <= i) by lia;
      assert (Himlen : i + m <= Zlength l) by (rewrite Hzl; lia);
      unfold match_progress in Hmp; destruct Hmp as [Hmp1 _];
      rewrite Hjm in Hmp1; apply Hmp1 in Hok; unfold match_prefix in Hok;
      assert (Hspec : forall (a b : list Z),
        list_eq_zb a b = true <->
        (Zlength a = Zlength b /\ forall k, 0 <= k < Zlength a -> Znth k a 0 = Znth k b 0))
      by (induction a as [|a0 a' IH]; intros [|b0 b']; simpl;
          try (split; [intros _; split; [reflexivity | intros k [_ Hk]; lia] | intros _; reflexivity]);
          try (split; [discriminate | intros [Hl _]; simpl in Hl; lia]);
          rewrite andb_true_iff; destruct (IH b') as [Hfwd Hbwd];
          split;
          [ intros [Heqb Hleq]; apply Hfwd in Hleq; destruct Hleq as [Hlen Hk];
            split; [simpl; lia | ];
            intros k [Hgek Hltk];
            destruct (Z.eq_dec k 0) as [Hk0 | Hk0];
            [ subst k; rewrite !Znth0_cons; apply (proj1 (Z.eqb_eq a0 b0)); exact Heqb
            | assert (Hkpos : (0 < k)%Z) by lia;
              rewrite !Znth_cons by lia;
              apply Hk; split; [lia | simpl; lia] ]
          | intros [Hlen Hk]; split;
            [ assert (Hk0 : 0 <= 0 < Zlength (a0 :: a')) by (simpl; lia);
              specialize (Hk 0 Hk0); rewrite !Znth0_cons in Hk;
              apply (proj1 (Z.eqb_eq a0 b0)); exact Hk
            | apply Hbwd; split; [simpl in Hlen; lia | ];
              intros k [Hgek Hltk];
              assert (Hkpos : (0 < k)%Z) by lia;
              specialize (Hk k (conj Hgek (ltac:(simpl; lia))));
              rewrite !Znth_cons in Hk by lia;
              exact Hk ] ]);
      assert (Hleq : list_eq_zb (sublist i (i + m) l) sub = true).
      { apply (proj1 (Hspec (sublist i (i + m) l) sub)).
        split.
        - rewrite Zlength_sublist by lia. rewrite Hzs. lia.
        - intros k [Hk1 Hk2].
          assert (Hsl : Zlength (sublist i (i + m) l) = m) by (rewrite Zlength_sublist by lia; rewrite Hzs; lia).
          rewrite Hsl in Hk2.
          rewrite Znth_sublist by lia.
          rewrite (Z.add_comm k i).
          apply Hok. split; [lia | lia]. }
      assert (Hmat : match_at_zb i l sub = true).
      { unfold match_at_zb. rewrite Hzs, Hzl.
        assert (H1 : Z.ltb 0 (Zlength sub) = true) by (rewrite Hzs; apply Z.ltb_lt; lia).
        rewrite H1.
        assert (H2 : Z.leb (i + Zlength sub) (Zlength l) = true) by (rewrite Hzs, Hzl; apply Z.leb_le; lia).
        rewrite H2.
        simpl. exact Hleq. }
      assert (Hstep : count_matches_upto (i + 1) l sub =
                     count_matches_upto i l sub + (if match_at_zb i l sub then 1 else 0)).
      { assert (Hstep_lem : forall z, 0 <= z ->
          count_matches_upto (z + 1) l sub = count_matches_upto z l sub + (if match_at_zb z l sub then 1 else 0)).
        { intros z Hz. unfold count_matches_upto.
          assert (Hnat : Z.to_nat (z + 1) = S (Z.to_nat z)) by (rewrite Z2Nat.inj_add by lia; simpl; lia).
          rewrite Hnat. cbn [count_matches_upto_nat].
          rewrite Z2Nat.id by lia. reflexivity. }
        apply Hstep_lem. exact Him. }
      rewrite Hmat in Hstep. simpl in Hstep.
      lia
    end.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    match goal with
    | Hzl : Zlength l = n, Hzs : Zlength sub = m, Hout : out = count_matches_upto i l sub,
      Hmp : match_progress i j ok l sub, Hok : ok <> 1 |- _ =>
      assert (Hjm : j = m) by lia;
      assert (Him : 0 <= i) by lia;
      assert (Himlen : i + m <= Zlength l) by (rewrite Hzl; lia);
      unfold match_progress in Hmp; destruct Hmp as [Hmp1 Hmp2];
      rewrite Hjm in Hmp2;
      assert (Hok0 : ok = 0) by lia;
      apply Hmp2 in Hok0; unfold mismatch_prefix in Hok0;
      destruct Hok0 as [km [Hkmr Hkmne]];
      assert (Hspec : forall (a b : list Z),
        list_eq_zb a b = true <->
        (Zlength a = Zlength b /\ forall k, 0 <= k < Zlength a -> Znth k a 0 = Znth k b 0))
      by (induction a as [|a0 a' IH]; intros [|b0 b']; simpl;
          try (split; [intros _; split; [reflexivity | intros k [_ Hk]; lia] | intros _; reflexivity]);
          try (split; [discriminate | intros [Hl _]; simpl in Hl; lia]);
          rewrite andb_true_iff; destruct (IH b') as [Hfwd Hbwd];
          split;
          [ intros [Heqb Hleq]; apply Hfwd in Hleq; destruct Hleq as [Hlen Hk];
            split; [simpl; lia | ];
            intros k [Hgek Hltk];
            destruct (Z.eq_dec k 0) as [Hk0 | Hk0];
            [ subst k; rewrite !Znth0_cons; apply (proj1 (Z.eqb_eq a0 b0)); exact Heqb
            | assert (Hkpos : (0 < k)%Z) by lia;
              rewrite !Znth_cons by lia;
              apply Hk; split; [lia | simpl; lia] ]
          | intros [Hlen Hk]; split;
            [ assert (Hk0 : 0 <= 0 < Zlength (a0 :: a')) by (simpl; lia);
              specialize (Hk 0 Hk0); rewrite !Znth0_cons in Hk;
              apply (proj1 (Z.eqb_eq a0 b0)); exact Hk
            | apply Hbwd; split; [simpl in Hlen; lia | ];
              intros k [Hgek Hltk];
              assert (Hkpos : (0 < k)%Z) by lia;
              specialize (Hk k (conj Hgek (ltac:(simpl; lia))));
              rewrite !Znth_cons in Hk by lia;
              exact Hk ] ]);
      assert (Hmat : match_at_zb i l sub = false).
      { unfold match_at_zb. rewrite Hzs, Hzl.
        assert (H1 : Z.ltb 0 (Zlength sub) = true) by (rewrite Hzs; apply Z.ltb_lt; lia).
        rewrite H1.
        assert (H2 : Z.leb (i + Zlength sub) (Zlength l) = true) by (rewrite Hzs, Hzl; apply Z.leb_le; lia).
        rewrite H2.
        simpl.
        destruct (list_eq_zb (sublist i (i + m) l) sub) eqn:E.
        - apply (proj1 (Hspec (sublist i (i + m) l) sub)) in E.
          destruct E as [Hlen Hk].
          assert (Hsl : Zlength (sublist i (i + m) l) = m) by (rewrite Zlength_sublist by lia; rewrite Hzs; lia).
          exfalso.
          assert (Hkmeq : Znth (i + km) l 0 = Znth km (sublist i (i + m) l) 0).
          { rewrite Hsl. rewrite Znth_sublist by lia. rewrite (Z.add_comm km i). reflexivity. }
          assert (Hksub : Znth km sub 0 = Znth km (sublist i (i + m) l) 0) by (apply Hk; rewrite Hsl; lia).
          rewrite Hksub in Hkmne. rewrite Hkmeq in Hkmne. lia.
        - reflexivity. }
      assert (Hstep : count_matches_upto (i + 1) l sub =
                     count_matches_upto i l sub + (if match_at_zb i l sub then 1 else 0)).
      { assert (Hstep_lem : forall z, 0 <= z ->
          count_matches_upto (z + 1) l sub = count_matches_upto z l sub + (if match_at_zb z l sub then 1 else 0)).
        { intros z Hz. unfold count_matches_upto.
          assert (Hnat : Z.to_nat (z + 1) = S (Z.to_nat z)) by (rewrite Z2Nat.inj_add by lia; simpl; lia).
          rewrite Hnat. cbn [count_matches_upto_nat].
          rewrite Z2Nat.id by lia. reflexivity. }
        apply Hstep_lem. exact Him. }
      rewrite Hmat in Hstep. simpl in Hstep.
      lia
    end.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    match goal with
    | Hzl : Zlength l = n, Hzs : Zlength sub = m, Hout : out = count_matches_upto i l sub,
      Higt : i > n - m |- _ =>
      assert (Hcmu_split : forall (fuel lo : nat), lo <= fuel ->
        (forall k, Z.of_nat lo <= k < Z.of_nat fuel -> match_at_zb k l sub = false) ->
        count_matches_upto_nat fuel l sub = count_matches_upto_nat lo l sub)
      by (induction fuel as [|f IH]; intros lo Hlo Hf;
          [ assert (Hlo0 : lo = 0%nat) by lia; subst; cbn [count_matches_upto_nat]; reflexivity
          | cbn [count_matches_upto_nat];
            assert (Hmatch : match_at_zb (Z.of_nat f) l sub = false)
              by (apply Hf; split; [lia | rewrite Nat2Z.inj_succ; lia]);
            rewrite Hmatch; simpl; rewrite Nat.add_0_r;
            apply IH; [ lia | intros k [Hk1 Hk2]; apply Hf; split; [lia | rewrite Nat2Z.inj_succ; lia] ]);
      unfold problem_18_spec, count_matches_upto in *;
      assert (Hi : i = n - m + 1) by lia;
      rewrite Hi in Hout;
      assert (Hnmpos : 0 <= n - m + 1) by lia;
      assert (Hposm : 0 <= m) by lia;
      assert (Hposn : 0 <= n) by lia;
      assert (Hle : (Z.to_nat (n - m + 1) <= Z.to_nat n)%nat) by (rewrite Z2Nat.inj_add by lia; rewrite Z2Nat.inj_sub by lia; lia);
      rewrite <- (Hcmu_split (Z.to_nat n) (Z.to_nat (n - m + 1)) Hle);
      intros k [Hk1 Hk2];
      unfold match_at_zb; rewrite Hzs, Hzl;
      rewrite (Z.leb_gt (k + m) n) by lia;
      rewrite andb_false_r, andb_false_l; reflexivity
    end.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    match goal with
    | Hzl : Zlength l = n, Hzs : Zlength sub = m, Hmn : m > n |- _ =>
      unfold problem_18_spec, count_matches_upto;
      assert (Hposn : 0 <= n) by lia;
      assert (Hcmu_all_false : forall (fuel : nat),
        (forall k, 0 <= k < Z.of_nat fuel -> match_at_zb k l sub = false) ->
        count_matches_upto_nat fuel l sub = 0)
      by (induction fuel as [|f IH]; intros Hf;
          [ cbn [count_matches_upto_nat]; reflexivity
          | cbn [count_matches_upto_nat];
            assert (Hmatch : match_at_zb (Z.of_nat f) l sub = false)
              by (apply Hf; split; [lia | rewrite Nat2Z.inj_succ; lia]);
            rewrite Hmatch; simpl; rewrite Nat.add_0_r;
            apply IH; intros k [Hk1 Hk2]; apply Hf; split; [lia | rewrite Nat2Z.inj_succ; lia] ]);
      apply Hcmu_all_false.
      intros k [Hk1 Hk2].
      rewrite Z2Nat.id in Hk2 by lia.
      unfold match_at_zb. rewrite Hzs, Hzl.
      rewrite (Z.leb_gt (k + m) n) by lia.
      rewrite andb_false_r, andb_false_l. reflexivity
    end.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    match goal with
    | Hzl : Zlength l = n, Hzs : Zlength sub = m, Hm0 : m = 0 |- _ =>
      unfold problem_18_spec, count_matches_upto;
      assert (Hposn : 0 <= n) by lia;
      assert (Hcmu_all_false : forall (fuel : nat),
        (forall k, 0 <= k < Z.of_nat fuel -> match_at_zb k l sub = false) ->
        count_matches_upto_nat fuel l sub = 0)
      by (induction fuel as [|f IH]; intros Hf;
          [ cbn [count_matches_upto_nat]; reflexivity
          | cbn [count_matches_upto_nat];
            assert (Hmatch : match_at_zb (Z.of_nat f) l sub = false)
              by (apply Hf; split; [lia | rewrite Nat2Z.inj_succ; lia]);
            rewrite Hmatch; simpl; rewrite Nat.add_0_r;
            apply IH; intros k [Hk1 Hk2]; apply Hf; split; [lia | rewrite Nat2Z.inj_succ; lia] ]);
      apply Hcmu_all_false.
      intros k [Hk1 Hk2].
      rewrite Z2Nat.id in Hk2 by lia.
      unfold match_at_zb. rewrite Hzs, Hm0.
      rewrite Z.ltb_lt0. reflexivity
    end.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    match goal with
    | Hzl : Zlength l = n, Hn0 : n = 0 |- _ =>
      unfold problem_18_spec, count_matches_upto.
      rewrite Hn0. cbn [count_matches_upto_nat]. reflexivity
    end.
Qed.
