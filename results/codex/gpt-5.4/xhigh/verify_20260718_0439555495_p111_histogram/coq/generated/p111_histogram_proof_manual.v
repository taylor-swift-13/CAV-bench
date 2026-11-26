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
From SimpleC.EE.CAV.verify_20260718_0439555495_p111_histogram Require Import p111_histogram_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
From SimpleC.EE.CAV.verify_20260718_0439555495_p111_histogram.deps Require Import p111_histogram.
Local Open Scope sac.

Lemma proof_of_histogram_safety_wit_15 : histogram_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_111_scan_state_z in PreH16.
    destruct PreH16 as [_ [_ Hbounds]].
    assert (Hcur : 0 <= Znth i (c_string input) 0 < 256) by lia.
    specialize (Hbounds _ Hcur).
    lia.
  - dump_pre_spatial.
    unfold problem_111_scan_state_z in PreH16.
    destruct PreH16 as [_ [_ Hbounds]].
    assert (Hcur : 0 <= Znth i (c_string input) 0 < 256) by lia.
    specialize (Hbounds _ Hcur).
    lia.
Qed.

Lemma proof_of_histogram_entail_wit_1 : histogram_entail_wit_1.
Proof.
  right.
  intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    change (sublist 0 0 (counts_at_111 input 0)) with (@nil Z).
    reflexivity.
Qed.

Lemma proof_of_histogram_entail_wit_2 : histogram_entail_wit_2.
Proof.
  right.
  intros.
  assert (Hcounts0 : counts_at_111 input 0 = repeat 0 256) by (vm_compute; reflexivity).
  assert (Hlen : Zlength (repeat 0 256) = 256) by (vm_compute; reflexivity).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite Hcounts0.
    rewrite (sublist_split 0 (i + 1) i (repeat 0 256)).
    2: lia.
    2: rewrite Hlen; lia.
    rewrite (sublist_single 0 i (repeat 0 256)).
    2: rewrite Hlen; lia.
    rewrite Znth_repeat.
    reflexivity.
Qed.

Lemma proof_of_histogram_entail_wit_3 : histogram_entail_wit_3.
Proof.
  right.
  intros.
  assert (Hi : i = 256) by lia.
  assert (Hcounts0 : counts_at_111 input 0 = repeat 0 256) by (vm_compute; reflexivity).
  assert (Hlen : Zlength (repeat 0 256) = 256) by (vm_compute; reflexivity).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      subst i.
      unfold problem_111_scan_state_z.
      rewrite Hcounts0.
      rewrite (sublist_self (repeat 0 256) 256) by exact Hlen.
      split.
      * reflexivity.
      * split.
        -- subst max. vm_compute. reflexivity.
        -- intros z Hz.
           rewrite Znth_repeat.
           lia.
    + dump_pre_spatial.
      apply string_length_nonneg.
Qed.

Lemma proof_of_histogram_entail_wit_4_1 : histogram_entail_wit_4_1.
Proof.
  right.
  intros.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hchar : Znth i input 0 = Znth i (c_string input) 0).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        reflexivity. }
      assert (Hprefix :
          prefix_letters_111 input (i + 1) =
          prefix_letters_111 input i ++ (Znth i input 0 :: nil)).
      { unfold prefix_letters_111.
        unfold string_length in *.
        change (filter non_space_111 (sublist 0 (i + 1) input) =
                filter non_space_111 (sublist 0 i input) ++ (Znth i input 0 :: nil)).
        rewrite (sublist_split 0 (i + 1) i input) by lia.
        rewrite (sublist_single 0 i input) by lia.
        rewrite filter_app.
        simpl.
        unfold non_space_111.
        rewrite Hchar.
        destruct (Z.eqb_spec (Znth i (c_string input) 0) 32); [contradiction|].
        reflexivity. }
      unfold problem_111_scan_state_z in PreH17 |- *.
      destruct PreH17 as [Hcounts [Hmax Hbounds]].
      assert (Hlen_counts : Zlength counts_2 = 256).
      { rewrite Hcounts.
        unfold counts_at_111, byte_domain_111.
        rewrite !Zlength_correct.
        rewrite !length_map, seq_length.
        reflexivity. }
      assert (Hlen_rhs_nat :
          Datatypes.length
            (replace_Znth (Znth i (c_string input) 0)
               (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) = 256%nat).
      { apply Nat2Z.inj.
        rewrite <- !Zlength_correct.
        rewrite Zlength_replace_Znth.
        exact Hlen_counts. }
      split.
      * apply list_eq_nth with (d := 0).
        -- apply Nat2Z.inj.
           rewrite <- !Zlength_correct.
           rewrite Zlength_replace_Znth.
           rewrite Hlen_counts.
           unfold counts_at_111, byte_domain_111.
           rewrite !Zlength_correct.
           rewrite !length_map, seq_length.
           reflexivity.
        -- intros n Hn.
           assert (Hn256 : (n < 256)%nat).
           { rewrite Hlen_rhs_nat in Hn.
             exact Hn. }
           replace (nth n (counts_at_111 input (i + 1)) 0)
             with (Znth (Z.of_nat n) (counts_at_111 input (i + 1)) 0)
             by (unfold Znth; rewrite Nat2Z.id; reflexivity).
           replace
             (nth n
                (replace_Znth (Znth i (c_string input) 0)
                   (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
             with
             (Znth (Z.of_nat n)
                (replace_Znth (Znth i (c_string input) 0)
                   (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
             by (unfold Znth; rewrite Nat2Z.id; reflexivity).
           unfold Znth.
           replace (Z.to_nat (Z.of_nat n)) with n by lia.
           unfold counts_at_111 at 1, byte_domain_111 at 1.
           assert (Hn_map : (n < Datatypes.length (map Z.of_nat (seq 0 256)))%nat).
           { rewrite map_length, seq_length.
             exact Hn256. }
           assert (Hn_seq : (n < Datatypes.length (seq 0 256))%nat).
           { rewrite seq_length.
             exact Hn256. }
           rewrite map_nth_len with (dy := 0) by exact Hn_map.
           replace (nth n (map Z.of_nat (seq 0 256)) 0)
             with (Z.of_nat (nth n (seq 0 256) 0%nat))
             by (symmetry; apply map_nth_len; exact Hn_seq).
           rewrite seq_nth by exact Hn256.
           simpl.
           rewrite Hprefix.
           unfold count_byte_111.
           rewrite count_occ_app.
           simpl.
           destruct (Z.eq_dec (Z.of_nat n) (Znth i input 0)) as [Heq | Hneq].
           ++ assert (Hidx : Z.of_nat n = Znth i (c_string input) 0).
              { rewrite <- Hchar.
                exact Heq. }
              rewrite Hidx.
              rewrite Nat2Z.inj_add.
              replace
                (nth n
                   (replace_Znth (Z.of_nat n)
                      (Znth (Z.of_nat n) counts_2 0 + 1) counts_2) 0)
                with
                (Znth (Z.of_nat n)
                   (replace_Znth (Z.of_nat n)
                      (Znth (Z.of_nat n) counts_2 0 + 1) counts_2) 0)
                by (unfold Znth; rewrite Nat2Z.id; reflexivity).
              replace
                (Znth (Z.of_nat n)
                   (replace_Znth (Z.of_nat n)
                      (Znth (Z.of_nat n) counts_2 0 + 1) counts_2) 0)
                with (Znth (Z.of_nat n) counts_2 0 + 1)
                by (symmetry; apply Znth_replace_Znth_Same; rewrite Hlen_counts; lia).
              assert (Hcount_lookup :
                  Znth (Z.of_nat n) (counts_at_111 input i) 0 =
                  count_byte_111 (prefix_letters_111 input i) (Z.of_nat n)).
              { unfold counts_at_111, byte_domain_111, Znth.
                replace (Z.to_nat (Z.of_nat n)) with n by lia.
                replace
                  (nth n
                     (map (count_byte_111 (prefix_letters_111 input i))
                        (map Z.of_nat (seq 0 256))) 0)
                  with
                  (count_byte_111 (prefix_letters_111 input i)
                     (nth n (map Z.of_nat (seq 0 256)) 0))
                  by (symmetry; apply map_nth_len; exact Hn_map).
                replace (nth n (map Z.of_nat (seq 0 256)) 0)
                  with (Z.of_nat (nth n (seq 0 256) 0%nat))
                  by (symmetry; apply map_nth_len; exact Hn_seq).
                rewrite seq_nth by exact Hn256.
                reflexivity. }
              rewrite <- Hcounts in Hcount_lookup.
              rewrite Hcount_lookup.
              simpl.
              lia.
           ++ destruct (Z.eq_dec (Znth i input 0) (Z.of_nat n)) as [Heq' | _].
              { contradiction. }
              rewrite Nat2Z.inj_add.
              simpl.
              replace
                (nth n
                   (replace_Znth (Znth i (c_string input) 0)
                      (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
                with
                (Znth (Z.of_nat n)
                   (replace_Znth (Znth i (c_string input) 0)
                      (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
                by (unfold Znth; rewrite Nat2Z.id; reflexivity).
              replace (nth n counts_2 0) with (Znth (Z.of_nat n) counts_2 0)
                by (unfold Znth; rewrite Nat2Z.id; reflexivity).
              replace
                (Znth (Z.of_nat n)
                   (replace_Znth (Znth i (c_string input) 0)
                      (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
                with (Znth (Z.of_nat n) counts_2 0)
                by (apply Znth_replace_Znth_Diff; rewrite Hlen_counts; rewrite Hchar; lia).
              assert (Hcount_lookup :
                  Znth (Z.of_nat n) (counts_at_111 input i) 0 =
                  count_byte_111 (prefix_letters_111 input i) (Z.of_nat n)).
              { unfold counts_at_111, byte_domain_111, Znth.
                replace (Z.to_nat (Z.of_nat n)) with n by lia.
                replace
                  (nth n
                     (map (count_byte_111 (prefix_letters_111 input i))
                        (map Z.of_nat (seq 0 256))) 0)
                  with
                  (count_byte_111 (prefix_letters_111 input i)
                     (nth n (map Z.of_nat (seq 0 256)) 0))
                  by (symmetry; apply map_nth_len; exact Hn_map).
                replace (nth n (map Z.of_nat (seq 0 256)) 0)
                  with (Z.of_nat (nth n (seq 0 256) 0%nat))
                  by (symmetry; apply map_nth_len; exact Hn_seq).
                rewrite seq_nth by exact Hn256.
                reflexivity. }
              rewrite <- Hcounts in Hcount_lookup.
              rewrite Hcount_lookup.
              simpl.
              lia.
      * split.
        -- assert (Hub_old : upperbound max counts_2).
           { rewrite Hmax.
             apply upperbound_intro_Znth.
             intros j Hj.
             pose proof (fold_right_max_upperbound counts_2) as Hub.
             exact (upperbound_Znth (fold_right Z.max 0 counts_2) counts_2 j Hub Hj). }
           assert (Hub_new :
               upperbound
                 (Znth (Znth i (c_string input) 0)
                    (replace_Znth (Znth i (c_string input) 0)
                       (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
                 (replace_Znth (Znth i (c_string input) 0)
                    (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2)).
           { apply upperbound_intro_Znth.
             intros j Hj.
             destruct (Z.eq_dec j (Znth i (c_string input) 0)) as [-> | Hneq].
             - rewrite Znth_replace_Znth_Same by (rewrite Hlen_counts; lia).
               lia.
             - rewrite Znth_replace_Znth_Diff by (rewrite Hlen_counts; lia).
               pose proof (upperbound_Znth max counts_2 j Hub_old Hj) as Hold.
               assert (Hnew_ge :
                   max <=
                   Znth (Znth i (c_string input) 0)
                     (replace_Znth (Znth i (c_string input) 0)
                        (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0) by lia.
               lia. }
           apply Z.le_antisymm.
           ++ apply fold_right_max_le_upper; [lia | exact Hub_new].
           ++ assert (Hidx_range :
                0 <= Znth i (c_string input) 0 <
                Zlength
                  (replace_Znth (Znth i (c_string input) 0)
                     (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2)).
              { rewrite Zlength_replace_Znth.
                rewrite Hlen_counts.
                lia. }
              pose proof
                (upperbound_Znth
                   (fold_right Z.max 0
                      (replace_Znth (Znth i (c_string input) 0)
                         (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2))
                   (replace_Znth (Znth i (c_string input) 0)
                      (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2)
                   (Znth i (c_string input) 0)
                   (fold_right_max_upperbound
                      (replace_Znth (Znth i (c_string input) 0)
                         (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2))
                   Hidx_range) as Hle.
              rewrite Znth_replace_Znth_Same in Hle by (rewrite Hlen_counts; lia).
              exact Hle.
        -- intros z Hz.
           destruct (Z.eq_dec z (Znth i (c_string input) 0)) as [-> | Hneq].
           ++ rewrite Znth_replace_Znth_Same by (rewrite Hlen_counts; lia).
              specialize (Hbounds (Znth i (c_string input) 0) ltac:(lia)).
              lia.
           ++ rewrite Znth_replace_Znth_Diff by (rewrite Hlen_counts; lia).
              specialize (Hbounds z Hz).
              lia.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_4_2 : histogram_entail_wit_4_2.
Proof.
  right.
  intros.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hchar : Znth i input 0 = Znth i (c_string input) 0).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        reflexivity. }
      assert (Hprefix :
          prefix_letters_111 input (i + 1) =
          prefix_letters_111 input i ++ (Znth i input 0 :: nil)).
      { unfold prefix_letters_111.
        unfold string_length in *.
        change (filter non_space_111 (sublist 0 (i + 1) input) =
                filter non_space_111 (sublist 0 i input) ++ (Znth i input 0 :: nil)).
        rewrite (sublist_split 0 (i + 1) i input) by lia.
        rewrite (sublist_single 0 i input) by lia.
        rewrite filter_app.
        simpl.
        unfold non_space_111.
        rewrite Hchar.
        destruct (Z.eqb_spec (Znth i (c_string input) 0) 32); [contradiction|].
        reflexivity. }
      unfold problem_111_scan_state_z in PreH17 |- *.
      destruct PreH17 as [Hcounts [Hmax Hbounds]].
      assert (Hlen_counts : Zlength counts_2 = 256).
      { rewrite Hcounts.
        unfold counts_at_111, byte_domain_111.
        rewrite !Zlength_correct.
        rewrite !length_map, seq_length.
        reflexivity. }
      assert (Hlen_rhs_nat :
          Datatypes.length
            (replace_Znth (Znth i (c_string input) 0)
               (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) = 256%nat).
      { apply Nat2Z.inj.
        rewrite <- !Zlength_correct.
        rewrite Zlength_replace_Znth.
        exact Hlen_counts. }
      split.
      * apply list_eq_nth with (d := 0).
        -- apply Nat2Z.inj.
           rewrite <- !Zlength_correct.
           rewrite Zlength_replace_Znth.
           rewrite Hlen_counts.
           unfold counts_at_111, byte_domain_111.
           rewrite !Zlength_correct.
           rewrite !length_map, seq_length.
           reflexivity.
        -- intros n Hn.
           assert (Hn256 : (n < 256)%nat).
           { rewrite Hlen_rhs_nat in Hn.
             exact Hn. }
           replace (nth n (counts_at_111 input (i + 1)) 0)
             with (Znth (Z.of_nat n) (counts_at_111 input (i + 1)) 0)
             by (unfold Znth; rewrite Nat2Z.id; reflexivity).
           replace
             (nth n
                (replace_Znth (Znth i (c_string input) 0)
                   (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
             with
             (Znth (Z.of_nat n)
                (replace_Znth (Znth i (c_string input) 0)
                   (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
             by (unfold Znth; rewrite Nat2Z.id; reflexivity).
           unfold Znth.
           replace (Z.to_nat (Z.of_nat n)) with n by lia.
           unfold counts_at_111 at 1, byte_domain_111 at 1.
           assert (Hn_map : (n < Datatypes.length (map Z.of_nat (seq 0 256)))%nat).
           { rewrite map_length, seq_length.
             exact Hn256. }
           assert (Hn_seq : (n < Datatypes.length (seq 0 256))%nat).
           { rewrite seq_length.
             exact Hn256. }
           rewrite map_nth_len with (dy := 0) by exact Hn_map.
           replace (nth n (map Z.of_nat (seq 0 256)) 0)
             with (Z.of_nat (nth n (seq 0 256) 0%nat))
             by (symmetry; apply map_nth_len; exact Hn_seq).
           rewrite seq_nth by exact Hn256.
           simpl.
           rewrite Hprefix.
           unfold count_byte_111.
           rewrite count_occ_app.
           simpl.
           destruct (Z.eq_dec (Z.of_nat n) (Znth i input 0)) as [Heq | Hneq].
           ++ assert (Hidx : Z.of_nat n = Znth i (c_string input) 0).
              { rewrite <- Hchar.
                exact Heq. }
              rewrite Hidx.
              rewrite Nat2Z.inj_add.
              replace
                (nth n
                   (replace_Znth (Z.of_nat n)
                      (Znth (Z.of_nat n) counts_2 0 + 1) counts_2) 0)
                with
                (Znth (Z.of_nat n)
                   (replace_Znth (Z.of_nat n)
                      (Znth (Z.of_nat n) counts_2 0 + 1) counts_2) 0)
                by (unfold Znth; rewrite Nat2Z.id; reflexivity).
              replace
                (Znth (Z.of_nat n)
                   (replace_Znth (Z.of_nat n)
                      (Znth (Z.of_nat n) counts_2 0 + 1) counts_2) 0)
                with (Znth (Z.of_nat n) counts_2 0 + 1)
                by (symmetry; apply Znth_replace_Znth_Same; rewrite Hlen_counts; lia).
              assert (Hcount_lookup :
                  Znth (Z.of_nat n) (counts_at_111 input i) 0 =
                  count_byte_111 (prefix_letters_111 input i) (Z.of_nat n)).
              { unfold counts_at_111, byte_domain_111, Znth.
                replace (Z.to_nat (Z.of_nat n)) with n by lia.
                replace
                  (nth n
                     (map (count_byte_111 (prefix_letters_111 input i))
                        (map Z.of_nat (seq 0 256))) 0)
                  with
                  (count_byte_111 (prefix_letters_111 input i)
                     (nth n (map Z.of_nat (seq 0 256)) 0))
                  by (symmetry; apply map_nth_len; exact Hn_map).
                replace (nth n (map Z.of_nat (seq 0 256)) 0)
                  with (Z.of_nat (nth n (seq 0 256) 0%nat))
                  by (symmetry; apply map_nth_len; exact Hn_seq).
                rewrite seq_nth by exact Hn256.
                reflexivity. }
              rewrite <- Hcounts in Hcount_lookup.
              rewrite Hcount_lookup.
              simpl.
              lia.
           ++ destruct (Z.eq_dec (Znth i input 0) (Z.of_nat n)) as [Heq' | _].
              { contradiction. }
              rewrite Nat2Z.inj_add.
              simpl.
              replace
                (nth n
                   (replace_Znth (Znth i (c_string input) 0)
                      (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
                with
                (Znth (Z.of_nat n)
                   (replace_Znth (Znth i (c_string input) 0)
                      (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
                by (unfold Znth; rewrite Nat2Z.id; reflexivity).
              replace (nth n counts_2 0) with (Znth (Z.of_nat n) counts_2 0)
                by (unfold Znth; rewrite Nat2Z.id; reflexivity).
              replace
                (Znth (Z.of_nat n)
                   (replace_Znth (Znth i (c_string input) 0)
                      (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0)
                with (Znth (Z.of_nat n) counts_2 0)
                by (apply Znth_replace_Znth_Diff; rewrite Hlen_counts; rewrite Hchar; lia).
              assert (Hcount_lookup :
                  Znth (Z.of_nat n) (counts_at_111 input i) 0 =
                  count_byte_111 (prefix_letters_111 input i) (Z.of_nat n)).
              { unfold counts_at_111, byte_domain_111, Znth.
                replace (Z.to_nat (Z.of_nat n)) with n by lia.
                replace
                  (nth n
                     (map (count_byte_111 (prefix_letters_111 input i))
                        (map Z.of_nat (seq 0 256))) 0)
                  with
                  (count_byte_111 (prefix_letters_111 input i)
                     (nth n (map Z.of_nat (seq 0 256)) 0))
                  by (symmetry; apply map_nth_len; exact Hn_map).
                replace (nth n (map Z.of_nat (seq 0 256)) 0)
                  with (Z.of_nat (nth n (seq 0 256) 0%nat))
                  by (symmetry; apply map_nth_len; exact Hn_seq).
                rewrite seq_nth by exact Hn256.
                reflexivity. }
              rewrite <- Hcounts in Hcount_lookup.
              rewrite Hcount_lookup.
              simpl.
              lia.
      * split.
        -- assert (Hub_new :
               upperbound max
                 (replace_Znth (Znth i (c_string input) 0)
                    (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2)).
           { apply upperbound_intro_Znth.
             intros j Hj.
             destruct (Z.eq_dec j (Znth i (c_string input) 0)) as [-> | Hneq].
             - rewrite Znth_replace_Znth_Same by (rewrite Hlen_counts; lia).
               lia.
             - rewrite Znth_replace_Znth_Diff by (rewrite Hlen_counts; lia).
               specialize (Hbounds j).
               assert (0 <= j < 256) by (rewrite Hlen_counts in Hj; lia).
               specialize (Hbounds H).
               lia. }
           assert (Hexists_fold :
               forall l,
                 0 < Zlength l ->
                 (forall z, 0 <= z < Zlength l -> 0 <= Znth z l 0) ->
                 exists j, 0 <= j < Zlength l /\ Znth j l 0 = fold_right Z.max 0 l).
           { induction l as [| a l IH]; intros Hlen Hnonneg.
             - rewrite Zlength_nil in Hlen.
               lia.
             - destruct l as [| b l'].
               + exists 0.
                 split.
                 * rewrite Zlength_cons, Zlength_nil.
                   lia.
                 * rewrite Znth0_cons.
                   simpl.
                   lia.
               + simpl.
                 assert (Htail_nonneg :
                     forall z, 0 <= z < Zlength (b :: l') -> 0 <= Znth z (b :: l') 0).
                 { intros z Hz.
                   apply Hnonneg.
                   rewrite Zlength_cons.
                   lia. }
                 destruct (Z_ge_dec a (fold_right Z.max 0 (b :: l'))) as [Ha | Ha].
                 * exists 0.
                   split.
                   -- rewrite Zlength_cons.
                      lia.
                   -- rewrite Znth0_cons.
                      lia.
                 * destruct (IH ltac:(rewrite Zlength_cons in Hlen; lia) Htail_nonneg)
                     as [j [Hjrange Hjmax]].
                   exists (j + 1).
                   split.
                   -- rewrite Zlength_cons.
                      lia.
                   -- rewrite Znth_cons by lia.
                      replace (j + 1 - 1) with j by lia.
                      exact Hjmax. }
           assert (Hnonneg_counts :
               forall z, 0 <= z < Zlength counts_2 -> 0 <= Znth z counts_2 0).
           { intros z Hz.
             specialize (Hbounds z).
             assert (0 <= z < 256) by (rewrite Hlen_counts in Hz; lia).
             specialize (Hbounds H).
             lia. }
           destruct (Hexists_fold counts_2) as [j [Hjrange Hjmax]].
           { rewrite Hlen_counts.
             lia. }
           { exact Hnonneg_counts. }
           rewrite <- Hmax in Hjmax.
           assert (Hmax_nonneg : 0 <= max) by (rewrite <- Hjmax; apply Hnonneg_counts; exact Hjrange).
           assert (Hjneq : j <> Znth i (c_string input) 0).
           { intro Heq.
             subst j.
             rewrite Znth_replace_Znth_Same in PreH1 by (rewrite Hlen_counts; lia).
             rewrite Hjmax in PreH1.
             lia. }
           assert (Hj_updated :
               Znth j
                 (replace_Znth (Znth i (c_string input) 0)
                    (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2) 0 = max).
           { rewrite Znth_replace_Znth_Diff by (rewrite Hlen_counts; lia).
             exact Hjmax. }
           apply Z.le_antisymm.
           ++ apply fold_right_max_le_upper; [exact Hmax_nonneg | exact Hub_new].
           ++ assert (Hj_updated_range :
                0 <= j <
                Zlength
                  (replace_Znth (Znth i (c_string input) 0)
                     (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2)).
              { rewrite Zlength_replace_Znth.
                exact Hjrange. }
              pose proof
                (upperbound_Znth
                   (fold_right Z.max 0
                      (replace_Znth (Znth i (c_string input) 0)
                         (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2))
                   (replace_Znth (Znth i (c_string input) 0)
                      (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2)
                   j
                   (fold_right_max_upperbound
                      (replace_Znth (Znth i (c_string input) 0)
                         (Znth (Znth i (c_string input) 0) counts_2 0 + 1) counts_2))
                   Hj_updated_range) as Hle.
              rewrite Hj_updated in Hle.
              exact Hle.
        -- intros z Hz.
           destruct (Z.eq_dec z (Znth i (c_string input) 0)) as [-> | Hneq].
           ++ rewrite Znth_replace_Znth_Same by (rewrite Hlen_counts; lia).
              specialize (Hbounds (Znth i (c_string input) 0) ltac:(lia)).
              lia.
           ++ rewrite Znth_replace_Znth_Diff by (rewrite Hlen_counts; lia).
              specialize (Hbounds z Hz).
              lia.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_4_3 : histogram_entail_wit_4_3.
Proof.
  right.
  intros.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hrange : 0 <= Znth i (c_string input) 0 < 256).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        apply PreH10.
        lia. }
      lia.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hrange : 0 <= Znth i (c_string input) 0 < 256).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        apply PreH10.
        lia. }
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_4_4 : histogram_entail_wit_4_4.
Proof.
  right.
  intros.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hrange : 0 <= Znth i (c_string input) 0 < 256).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        apply PreH11.
        lia. }
      lia.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hrange : 0 <= Znth i (c_string input) 0 < 256).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        apply PreH11.
        lia. }
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_4_5 : histogram_entail_wit_4_5.
Proof.
  right.
  intros.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hchar : Znth i input 0 = Znth i (c_string input) 0).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        reflexivity. }
      assert (Hprefix : prefix_letters_111 input (i + 1) = prefix_letters_111 input i).
      { unfold prefix_letters_111.
        unfold string_length in *.
        change (filter non_space_111 (sublist 0 (i + 1) input) =
                filter non_space_111 (sublist 0 i input)).
        rewrite (sublist_split 0 (i + 1) i input) by lia.
        rewrite (sublist_single 0 i input) by lia.
        rewrite filter_app.
        simpl.
        rewrite Hchar.
        unfold non_space_111.
        rewrite Z.eqb_refl.
        simpl.
        rewrite app_nil_r.
        reflexivity. }
      unfold problem_111_scan_state_z in PreH14 |- *.
      destruct PreH14 as [Hcounts [Hmax Hbounds]].
      split.
      * rewrite Hcounts.
        unfold counts_at_111.
        rewrite Hprefix.
        reflexivity.
      * split.
        -- exact Hmax.
        -- intros z Hz.
           specialize (Hbounds z Hz).
           lia.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_5 : histogram_entail_wit_5.
Proof.
  right.
  intros.
  Exists (@nil Z).
  Exists (@nil Z).
  split_pure_spatial.
  - rewrite PreH5.
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_values 256).
    rewrite (CharArray.seg_empty out_keys 0 0).
    Intros.
    rewrite (IntArray.seg_empty out_values 0 0).
    Intros.
    entailer!.
  - split_pures.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      lia.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      lia.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      lia.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      lia.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      rewrite PreH5.
      reflexivity.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      rewrite PreH5.
      reflexivity.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      assumption.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      assumption.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      assumption.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      assumption.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      assumption.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      assumption.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      assumption.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      exact PreH13.
    + dump_pre_spatial.
      assert (Hi_eq : i = string_length input) by
        (apply c_string_zero_index_eq_length; try assumption; lia).
      subst i.
      unfold problem_111_output_prefix_z, selected_keys_111, selected_values_111.
      split; reflexivity.
Qed.

Lemma proof_of_histogram_entail_wit_6_1 : histogram_entail_wit_6_1.
Proof.
  right.
  intros.
  assert (Hkeys_hit :
      selected_keys_111 counts_2 max (i + 1) =
      app (selected_keys_111 counts_2 max i) (cons i nil)).
  { unfold selected_keys_111.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite seq_S.
    rewrite map_app.
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    rewrite PreH2.
    rewrite Z.eqb_refl.
    assert (Z.ltb 0 max = true) by (apply Z.ltb_lt; lia).
    rewrite H.
    reflexivity. }
  assert (Hvalues_hit :
      selected_values_111 counts_2 max (i + 1) =
      app (selected_values_111 counts_2 max i) (cons (Znth i counts_2 0) nil)).
  { unfold selected_values_111.
    rewrite Hkeys_hit.
    rewrite map_app.
    simpl.
    reflexivity. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_111_output_prefix_z in PreH19 |- *.
      destruct PreH19 as [Hkeys Hvalues].
      split.
      * rewrite Hkeys.
        symmetry.
        exact Hkeys_hit.
      * rewrite Hvalues.
        symmetry.
        exact Hvalues_hit.
    + dump_pre_spatial.
      rewrite PreH10.
      rewrite !Zlength_correct.
      rewrite app_length.
      simpl.
      lia.
    + dump_pre_spatial.
      rewrite PreH9.
      rewrite !Zlength_correct.
      rewrite app_length.
      simpl.
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_6_2 : histogram_entail_wit_6_2.
Proof.
  right.
  intros.
  assert (Hkeys_miss :
      selected_keys_111 counts_2 max (i + 1) =
      selected_keys_111 counts_2 max i).
  { unfold selected_keys_111.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite seq_S.
    rewrite map_app.
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    assert (Heqb : Z.eqb (Znth i counts_2 0) max = false) by
      (apply Z.eqb_neq; exact PreH1).
    rewrite Heqb.
    simpl.
    rewrite app_nil_r.
    reflexivity. }
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_111_output_prefix_z in PreH18 |- *.
    destruct PreH18 as [Hkeys Hvalues].
    split.
    + rewrite Hkeys.
      symmetry.
      exact Hkeys_miss.
    + rewrite Hvalues.
      unfold selected_values_111.
      rewrite Hkeys_miss.
      reflexivity.
Qed.

Lemma proof_of_histogram_entail_wit_6_3 : histogram_entail_wit_6_3.
Proof.
  right.
  intros.
  assert (Hkeys_miss :
      selected_keys_111 counts_2 max (i + 1) =
      selected_keys_111 counts_2 max i).
  { unfold selected_keys_111.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite seq_S.
    rewrite map_app.
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    assert (Z.ltb 0 max = false) by (apply Z.ltb_ge; lia).
    rewrite H.
    destruct (Z.eqb (Znth i counts_2 0) max); simpl; rewrite app_nil_r; reflexivity. }
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_111_output_prefix_z in PreH19 |- *.
    destruct PreH19 as [Hkeys Hvalues].
    split.
    + rewrite Hkeys.
      symmetry.
      exact Hkeys_miss.
    + rewrite Hvalues.
      unfold selected_values_111.
      rewrite Hkeys_miss.
      reflexivity.
Qed.
