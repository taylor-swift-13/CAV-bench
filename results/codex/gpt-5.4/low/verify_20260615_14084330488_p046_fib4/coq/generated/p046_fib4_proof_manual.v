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
From SimpleC.EE.CAV.verify_20260615_14084330488_p046_fib4 Require Import p046_fib4_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p046_fib4.
Local Open Scope sac.

Lemma proof_of_p046_fib4_safety_wit_14 : p046_fib4_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (H3 i ltac:(lia)) as Hi.
    lia.
  - dump_pre_spatial.
    pose proof (H3 i ltac:(lia)) as Hi.
    lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_15 : p046_fib4_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (H3 i ltac:(lia)) as Hi.
    lia.
  - dump_pre_spatial.
    pose proof (H3 i ltac:(lia)) as Hi.
    lia.
Qed.

Lemma proof_of_p046_fib4_safety_wit_16 : p046_fib4_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (H3 i ltac:(lia)) as Hi.
    lia.
  - dump_pre_spatial.
    pose proof (H3 i ltac:(lia)) as Hi.
    lia.
Qed.

Lemma proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply_r_atomic (store_int_undef_store_int (&( "next" )) (a + b + c + d)).
    cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      replace (i + 1 - 4) with (i - 3) by lia.
      rewrite H7.
      reflexivity.
    + dump_pre_spatial.
      replace (i + 1 - 3) with (i - 2) by lia.
      rewrite H8.
      reflexivity.
    + dump_pre_spatial.
      replace (i + 1 - 2) with (i - 1) by lia.
      rewrite H9.
      reflexivity.
    + dump_pre_spatial.
      assert (4 <= i <= 98 \/ i = 99) as Hi_cases by lia.
      destruct Hi_cases as [Hi_cases | ->].
      * destruct (Z.eq_dec i 4) as [-> | Hi_4].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 5) as [-> | Hi_5].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 6) as [-> | Hi_6].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 7) as [-> | Hi_7].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 8) as [-> | Hi_8].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 9) as [-> | Hi_9].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 10) as [-> | Hi_10].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 11) as [-> | Hi_11].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 12) as [-> | Hi_12].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 13) as [-> | Hi_13].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 14) as [-> | Hi_14].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 15) as [-> | Hi_15].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 16) as [-> | Hi_16].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 17) as [-> | Hi_17].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 18) as [-> | Hi_18].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 19) as [-> | Hi_19].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 20) as [-> | Hi_20].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 21) as [-> | Hi_21].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 22) as [-> | Hi_22].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 23) as [-> | Hi_23].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 24) as [-> | Hi_24].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 25) as [-> | Hi_25].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 26) as [-> | Hi_26].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 27) as [-> | Hi_27].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 28) as [-> | Hi_28].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 29) as [-> | Hi_29].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 30) as [-> | Hi_30].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 31) as [-> | Hi_31].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 32) as [-> | Hi_32].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 33) as [-> | Hi_33].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 34) as [-> | Hi_34].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 35) as [-> | Hi_35].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 36) as [-> | Hi_36].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 37) as [-> | Hi_37].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 38) as [-> | Hi_38].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 39) as [-> | Hi_39].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 40) as [-> | Hi_40].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 41) as [-> | Hi_41].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 42) as [-> | Hi_42].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 43) as [-> | Hi_43].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 44) as [-> | Hi_44].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 45) as [-> | Hi_45].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 46) as [-> | Hi_46].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 47) as [-> | Hi_47].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 48) as [-> | Hi_48].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 49) as [-> | Hi_49].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 50) as [-> | Hi_50].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 51) as [-> | Hi_51].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 52) as [-> | Hi_52].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 53) as [-> | Hi_53].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 54) as [-> | Hi_54].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 55) as [-> | Hi_55].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 56) as [-> | Hi_56].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 57) as [-> | Hi_57].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 58) as [-> | Hi_58].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 59) as [-> | Hi_59].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 60) as [-> | Hi_60].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 61) as [-> | Hi_61].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 62) as [-> | Hi_62].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 63) as [-> | Hi_63].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 64) as [-> | Hi_64].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 65) as [-> | Hi_65].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 66) as [-> | Hi_66].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 67) as [-> | Hi_67].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 68) as [-> | Hi_68].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 69) as [-> | Hi_69].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 70) as [-> | Hi_70].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 71) as [-> | Hi_71].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 72) as [-> | Hi_72].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 73) as [-> | Hi_73].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 74) as [-> | Hi_74].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 75) as [-> | Hi_75].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 76) as [-> | Hi_76].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 77) as [-> | Hi_77].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 78) as [-> | Hi_78].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 79) as [-> | Hi_79].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 80) as [-> | Hi_80].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 81) as [-> | Hi_81].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 82) as [-> | Hi_82].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 83) as [-> | Hi_83].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 84) as [-> | Hi_84].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 85) as [-> | Hi_85].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 86) as [-> | Hi_86].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 87) as [-> | Hi_87].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 88) as [-> | Hi_88].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 89) as [-> | Hi_89].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 90) as [-> | Hi_90].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 91) as [-> | Hi_91].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 92) as [-> | Hi_92].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 93) as [-> | Hi_93].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 94) as [-> | Hi_94].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 95) as [-> | Hi_95].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 96) as [-> | Hi_96].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 97) as [-> | Hi_97].
        { subst a b c d; vm_compute; reflexivity. }
        destruct (Z.eq_dec i 98) as [-> | Hi_98].
        { subst a b c d; vm_compute; reflexivity. }
        lia.
      * subst a b c d; vm_compute; reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_1 : p046_fib4_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold problem_46_spec.
    split.
    + lia.
    + assert (i = n_pre + 1) by lia.
      subst i.
      lia.
Qed.

Lemma proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold problem_46_spec.
    lia.
Qed.

Lemma proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold problem_46_spec.
    lia.
Qed.

Lemma proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold problem_46_spec.
    lia.
Qed.

Lemma proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold problem_46_spec.
    lia.
Qed.
