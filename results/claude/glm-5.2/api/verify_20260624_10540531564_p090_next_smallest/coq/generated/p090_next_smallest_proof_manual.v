Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260624_10540531564_p090_next_smallest Require Import p090_next_smallest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p090_next_smallest.
Local Open Scope sac.

(* entail_wit_1: loop invariant initialization (i=1) *)
Lemma proof_of_p090_next_smallest_entail_wit_1 : p090_next_smallest_entail_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre sorted_full_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial.
      assert (Hs : sorted_full_l = sorted_l_2).
      { rewrite <- (sublist_self sorted_full_l lst_size_pre H0). exact H1. }
      rewrite Hs. assumption.
    + dump_pre_spatial.
      assert (Hs : sorted_full_l = sorted_l_2).
      { rewrite <- (sublist_self sorted_full_l lst_size_pre H0). exact H1. }
      rewrite Hs. assumption.
    + dump_pre_spatial.
      unfold no_distinct_prefix. intros k [Hk1 Hk2]. lia.
Qed.

(* entail_wit_2: loop invariant preservation (lst[i] == lst[i-1], continue) *)
Lemma proof_of_p090_next_smallest_entail_wit_2 : p090_next_smallest_entail_wit_2.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre sorted_l_2).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold no_distinct_prefix in *.
      intros k [Hk1 Hk2].
      destruct (Z_lt_le_dec k i) as [Hklt | Hkge].
      * apply H6. split; assumption.
      * assert (k = i) by lia. subst. exact H.
Qed.

(* return_wit_3: return -1 when lst_size <= 1 *)
Lemma proof_of_p090_next_smallest_return_wit_3 : p090_next_smallest_return_wit_3.
Proof.
  pre_process.
  Exists input_l.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial.
      unfold problem_90_spec.
      cbv beta iota.
      left. split. reflexivity.
      intro Hxy.
      destruct Hxy as [x [y Hxy]].
      destruct Hxy as [Hx [Hy Hne]].
      assert (Hlen : Zlength input_l <= 1) by (rewrite <- H3; lia).
      rewrite Zlength_correct in Hlen.
      destruct input_l as [|a l'].
      * simpl in Hx. contradiction.
      * destruct l' as [|b l''].
        -- destruct Hx as [Hx | Hx]; [| contradiction].
           destruct Hy as [Hy | Hy]; [| contradiction].
           subst. contradiction.
        -- simpl in Hlen. lia.
    + dump_pre_spatial. assumption.
Qed.

(* return_wit_1: return -1 after loop exit (i >= lst_size_pre) *)
Lemma proof_of_p090_next_smallest_return_wit_1 : p090_next_smallest_return_wit_1.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre sorted_l).
  - split_pures.
    + dump_pre_spatial.
      (* All elements at valid positions equal Znth 0 sorted_l 0 *)
      assert (Hall :
        forall (j : nat), Z.of_nat j < lst_size_pre ->
        Znth (Z.of_nat j) sorted_l 0 = Znth 0 sorted_l 0).
      { induction j.
        - reflexivity.
        - intro Hj.
          assert (1 <= Z.of_nat (S j)) by lia.
          assert (Hi_eq : i = lst_size_pre) by lia.
          unfold no_distinct_prefix in H5.
          specialize (H5 (Z.of_nat (S j))).
          assert (Z.of_nat (S j) < i) by lia.
          specialize (H5 (conj H6 H7)).
          rewrite H5.
          assert (Heq : Z.of_nat (S j) - 1 = Z.of_nat j) by lia.
          rewrite Heq.
          apply IHj. lia. }
      (* No two distinct elements in sorted_l *)
      assert (Hno_distinct_sorted :
        ~ exists x y, In x sorted_l /\ In y sorted_l /\ x <> y).
      { intro Hcontra.
        destruct Hcontra as [x [y Hcontra2]].
        destruct Hcontra2 as [Hx [Hy Hxy]].
        destruct (@In_nth_error _ sorted_l x Hx) as [nx Hnex].
        destruct (@In_nth_error _ sorted_l y Hy) as [ny Hney].
        assert (Hnx_lt : (nx < length sorted_l)%nat).
        { destruct (le_lt_dec (length sorted_l) nx) as [Hle | Hlt].
          - exfalso. apply nth_error_None in Hle. rewrite Hle in Hnex. discriminate.
          - exact Hlt. }
        assert (Hny_lt : (ny < length sorted_l)%nat).
        { destruct (le_lt_dec (length sorted_l) ny) as [Hle | Hlt].
          - exfalso. apply nth_error_None in Hle. rewrite Hle in Hney. discriminate.
          - exact Hlt. }
        assert (Hxval : Znth (Z.of_nat nx) sorted_l 0 = x).
        { pose proof (Znth_indep sorted_l (Z.of_nat nx) 0 x) as Hzi.
          assert (Hz : 0 <= Z.of_nat nx < Zlength sorted_l).
          { rewrite Zlength_correct. split. lia. apply Nat2Z.inj_lt. exact Hnx_lt. }
          specialize (Hzi Hz). rewrite Hzi.
          unfold Znth. assert (Hconv : Z.to_nat (Z.of_nat nx) = nx) by lia. rewrite Hconv.
          apply nth_error_nth with (d := x) in Hnex. assumption. }
        assert (Hyval : Znth (Z.of_nat ny) sorted_l 0 = y).
        { pose proof (Znth_indep sorted_l (Z.of_nat ny) 0 y) as Hzi.
          assert (Hz : 0 <= Z.of_nat ny < Zlength sorted_l).
          { rewrite Zlength_correct. split. lia. apply Nat2Z.inj_lt. exact Hny_lt. }
          specialize (Hzi Hz). rewrite Hzi.
          unfold Znth. assert (Hconv : Z.to_nat (Z.of_nat ny) = ny) by lia. rewrite Hconv.
          apply nth_error_nth with (d := y) in Hney. assumption. }
        assert (Hx0 : Znth (Z.of_nat nx) sorted_l 0 = Znth 0 sorted_l 0).
        { apply Hall. rewrite H2, Zlength_correct. apply Nat2Z.inj_lt. exact Hnx_lt. }
        assert (Hy0 : Znth (Z.of_nat ny) sorted_l 0 = Znth 0 sorted_l 0).
        { apply Hall. rewrite H2, Zlength_correct. apply Nat2Z.inj_lt. exact Hny_lt. }
        rewrite Hxval in Hx0. rewrite Hyval in Hy0.
        congruence. }
      (* Transfer to input_l via Permutation *)
      unfold problem_90_spec.
      cbv beta iota.
      left. split. reflexivity.
      intro Hxy.
      apply Hno_distinct_sorted.
      destruct Hxy as [x [y Hxy2]].
      destruct Hxy2 as [Hx [Hy Hne]].
      exists x. exists y.
      repeat split.
      * eapply Permutation_in; [eassumption | eassumption].
      * eapply Permutation_in; [eassumption | eassumption].
      * assumption.
    + dump_pre_spatial. assumption.
Qed.

(* return_wit_2: return lst[i] when lst[i] != lst[i-1] *)
Lemma proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre sorted_l).
  - split_pures.
    + dump_pre_spatial.
      (* Extract sortedness *)
      unfold sorted_int_list_by in H4.
      assert (Heqb : Z.eqb 1 0 = false) by reflexivity.
      rewrite Heqb in H4. simpl in H4.
      (* Prefix lemma: all elements before i equal Znth 0 *)
      assert (Hprefix :
        forall (j : nat), Z.of_nat j < i ->
        Znth (Z.of_nat j) sorted_l 0 = Znth 0 sorted_l 0).
      { induction j.
        - reflexivity.
        - intro Hj.
          assert (H1j : 1 <= Z.of_nat (S j)) by lia.
          unfold no_distinct_prefix in H6.
          specialize (H6 (Z.of_nat (S j)) (conj H1j Hj)).
          rewrite H6.
          assert (Heq : Z.of_nat (S j) - 1 = Z.of_nat j) by lia.
          rewrite Heq.
          apply IHj. lia. }
      (* Sortedness: adjacent elements satisfy <= *)
      assert (Hadj : forall (j : nat), (j + 1 < length sorted_l)%nat ->
              nth j sorted_l 0 <= nth (j + 1) sorted_l 0).
      { assert (Hhelper : forall (l : list Z) (Hs : Sorted Z.le l) (j : nat),
              (j + 1 < length l)%nat -> nth j l 0 <= nth (j + 1) l 0).
        { induction l as [|a l IHl]; intros Hs j Hj.
          - cbn in Hj. lia.
          - destruct l as [|b l'].
            + cbn in Hj. lia.
            + destruct j as [|j'].
              * cbn. destruct (Sorted_inv Hs) as [_ Hhd].
                inversion Hhd; subst; try discriminate; try assumption.
              * destruct (Sorted_inv Hs) as [Hst' _].
                apply (IHl Hst' j').
                assert (Hlen : length (a :: b :: l') = S (length (b :: l'))) by reflexivity.
                rewrite Hlen in Hj. lia. }
        intros j Hj. apply (Hhelper sorted_l H4 j Hj). }
      (* Position lemma *)
      assert (Hpos : forall (y : Z), In y sorted_l ->
              exists (j : nat), Z.of_nat j < Zlength sorted_l /\ Znth (Z.of_nat j) sorted_l 0 = y).
      { intros y Hin.
        destruct (@In_nth_error _ sorted_l y Hin) as [n Hne].
        exists n.
        assert (Hn_lt : (n < length sorted_l)%nat).
        { destruct (Z_lt_le_dec (Z.of_nat n) (Z.of_nat (length sorted_l))) as [Hlt | Hge].
          - lia.
          - exfalso. assert (Hge2 : (length sorted_l <= n)%nat) by lia.
            apply nth_error_None in Hge2. rewrite Hge2 in Hne. discriminate. }
        split.
        - rewrite Zlength_correct. apply Nat2Z.inj_lt. exact Hn_lt.
        - pose proof (Znth_indep sorted_l (Z.of_nat n) 0 y) as Hzi.
          assert (Hz : 0 <= Z.of_nat n < Zlength sorted_l).
          { rewrite Zlength_correct. split. lia. apply Nat2Z.inj_lt. exact Hn_lt. }
          specialize (Hzi Hz). rewrite Hzi.
          unfold Znth. assert (Hconv : Z.to_nat (Z.of_nat n) = n) by lia. rewrite Hconv.
          apply nth_error_nth with (d := y) in Hne. assumption. }
      (* Znth(i-1) = Znth 0 (from prefix lemma) *)
      assert (Hi1_eq_0 : Znth (i - 1) sorted_l 0 = Znth 0 sorted_l 0).
      { assert (0 <= i - 1) by lia.
        assert (i - 1 < i) by lia.
        assert (Z.to_nat (i - 1) = pred (Z.to_nat i)).
        { assert (Z.to_nat i = S (Z.to_nat (i - 1))).
          { assert (Hi : i = (i - 1) + 1) by lia.
            rewrite Hi. rewrite Z2Nat.inj_add by lia. reflexivity. }
          lia. }
        rewrite H5.
        apply Hprefix. lia. }
      (* Znth 0 < Znth i (from sortedness and Znth i <> Znth(i-1) = Znth 0) *)
      assert (Hmin_lt : Znth 0 sorted_l 0 < Znth i sorted_l 0).
      { assert (Znth (i-1) sorted_l 0 <= Znth i sorted_l 0).
        { assert (Hlen : Z.to_nat lst_size_pre = length sorted_l).
          { rewrite Zlength_correct. lia. }
          assert (Hconv_i : Z.to_nat i = S (Z.to_nat (i-1))).
          { assert (Hi : i = (i-1) + 1) by lia.
            rewrite Hi. rewrite Z2Nat.inj_add by lia. reflexivity. }
          rewrite <- Hconv_i.
          unfold Znth.
          assert (Hj_lt : (Z.to_nat (i-1) + 1 < length sorted_l)%nat).
          { rewrite <- Hlen. assert (Z.to_nat (i-1) < Z.to_nat lst_size_pre).
            { pose proof (Zlength_nonneg sorted_l). rewrite Zlength_correct.
              destruct (Z.to_nat (i-1)) eqn:E1.
              - simpl. lia.
              - simpl. lia. }
            lia. }
          apply Hadj. exact Hj_lt. }
        rewrite Hi1_eq_0 in H. lia. }
      (* Prove problem_90_spec *)
      unfold problem_90_spec.
      cbv beta iota.
      right.
      exists (Znth 0 sorted_l 0).
      assert (Hperm_sym : Permutation sorted_l input_l) by (eapply Permutation_sym; eassumption).
      (* In (Znth 0 sorted_l 0) input_l *)
      assert (Hin0 : In (Znth 0 sorted_l 0) sorted_l).
      { assert (0 < Zlength sorted_l) by lia.
        apply nth_error_In.
        assert (Z.to_nat 0 < length sorted_l)%nat by (rewrite Zlength_correct; lia).
        apply nth_error_nth'. unfold Znth. rewrite Z2Nat.id by lia. reflexivity. }
      repeat split.
      * eapply Permutation_in; [exact Hperm_sym | exact Hin0].
      * (* forall x, In x input_l -> Znth 0 sorted_l 0 <= x *)
        intros x Hxin.
        apply Permutation_in with (l := sorted_l) in Hxin; [| exact Hperm_sym ].
        destruct (Hpos x Hxin) as [j [Hjlen Hjval]].
        assert (forall (k : nat), Z.of_nat k < Zlength sorted_l ->
                Znth 0 sorted_l 0 <= Znth (Z.of_nat k) sorted_l 0).
        { induction k.
          - intro. lia.
          - intro Hk.
            assert (Z.of_nat (S k) < Zlength sorted_l) by assumption.
            assert (Hadj_k : (k + 1 < length sorted_l)%nat).
            { rewrite Zlength_correct. pose proof (Zlength_nonneg sorted_l). lia. }
            specialize (Hadj k Hadj_k).
            unfold Znth in *.
            rewrite !Z2Nat.id by lia.
            lia. }
        specialize (H0 j Hjlen).
        unfold Znth in Hjval, H0.
        rewrite !Z2Nat.id in Hjval, H0 by lia.
        lia.
      * (* In (Znth i sorted_l 0) input_l *)
        assert (Hin_i : In (Znth i sorted_l 0) sorted_l).
        { apply nth_error_In.
          assert (0 <= i < Zlength sorted_l) by (split; [lia | assumption]).
          assert (Z.to_nat i < length sorted_l)%nat by (rewrite Zlength_correct; lia).
          apply nth_error_nth'. unfold Znth. rewrite Z2Nat.id by lia. reflexivity. }
        eapply Permutation_in; [exact Hperm_sym | exact Hin_i].
      * exact Hmin_lt.
      * (* forall y, In y input_l -> Znth 0 sorted_l 0 < y -> Znth i sorted_l 0 <= y *)
        intros y Hyin Hylt.
        apply Permutation_in with (l := sorted_l) in Hyin; [| exact Hperm_sym ].
        destruct (Hpos y Hyin) as [j [Hjlen Hjval]].
        destruct (Z_lt_le_dec (Z.of_nat j) i) as [Hjlt | Hjge].
        (* j < i: y = Znth 0, contradicting Hylt *)
        { specialize (Hprefix j Hjlt).
          unfold Znth in Hjval, Hprefix.
          rewrite !Z2Nat.id in Hjval, Hprefix by lia.
          lia. }
        (* j >= i: Znth i <= Znth j by sortedness *)
        { assert (forall (a b : nat), (a <= b)%nat ->
                  Z.of_nat b < Zlength sorted_l ->
                  Znth (Z.of_nat a) sorted_l 0 <= Znth (Z.of_nat b) sorted_l 0).
          { intros a b Hab Hblen.
            induction Hab.
            - lia.
            - assert (Z.of_nat (S n) < Zlength sorted_l) by lia.
              assert (Hadj_n : (n + 1 < length sorted_l)%nat).
              { rewrite Zlength_correct. pose proof (Zlength_nonneg sorted_l). lia. }
              specialize (Hadj n Hadj_n).
              unfold Znth in *.
              rewrite !Z2Nat.id by lia.
              lia. }
          assert (Hij : (Z.to_nat i <= Z.to_nat (Z.of_nat j))%nat) by lia.
          specialize (H1 (Z.to_nat i) (Z.to_nat (Z.of_nat j)) Hij Hjlen).
          unfold Znth in Hjval, H1.
          rewrite Z2Nat.id in Hjval by lia.
          rewrite !Z2Nat.id in H1 by lia.
          lia. }
    + dump_pre_spatial. assumption.
Qed.
