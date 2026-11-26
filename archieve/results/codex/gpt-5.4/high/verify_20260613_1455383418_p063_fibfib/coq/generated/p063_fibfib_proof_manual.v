Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Arith.Wf_nat.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import SimpleC.EE.CAV.verify_20260613_1455383418_p063_fibfib.p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260613_1455383418_p063_fibfib.deps.p063_fibfib.
Local Open Scope sac.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (((&( "next" ))) # Int |->_).
  - split_pures; dump_pre_spatial; unfold problem_63_pre in *;
      try assumption; try lia; try (vm_compute; reflexivity).
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2_1 : p063_fibfib_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (((&( "next" ))) # Int |->_).
  - split_pures; dump_pre_spatial;
      try assumption; try lia;
      match goal with
      | Hrange : fibfib_step_int_range _ |- _ =>
          pose proof (Hrange i ltac:(lia)) as Hr;
          destruct Hr as [Hab Habc];
          lia
      end.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2_2 : p063_fibfib_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  Exists next_2.
  split_pure_spatial.
  - cancel (((&( "next" ))) # Int |-> next_2).
  - split_pures; dump_pre_spatial;
      try assumption; try lia;
      match goal with
      | Hrange : fibfib_step_int_range _ |- _ =>
          pose proof (Hrange i ltac:(lia)) as Hr;
          destruct Hr as [Hab Habc];
          lia
      end.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_3_1 : p063_fibfib_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hrec_all :
    forall j,
      4 <= j <= 99 ->
      fibfib (j - 3) + fibfib (j - 2) + fibfib (j - 1) = fibfib j).
  {
    intros j Hj.
    destruct (Z.eq_dec j 4) as [->|Hj4]; [change (0 + 1 + 1 = 2); lia|].
    destruct (Z.eq_dec j 5) as [->|Hj5]; [change (1 + 1 + 2 = 4); lia|].
    destruct (Z.eq_dec j 6) as [->|Hj6]; [change (1 + 2 + 4 = 7); lia|].
    destruct (Z.eq_dec j 7) as [->|Hj7]; [change (2 + 4 + 7 = 13); lia|].
    destruct (Z.eq_dec j 8) as [->|Hj8]; [change (4 + 7 + 13 = 24); lia|].
    destruct (Z.eq_dec j 9) as [->|Hj9]; [change (7 + 13 + 24 = 44); lia|].
    destruct (Z.eq_dec j 10) as [->|Hj10]; [change (13 + 24 + 44 = 81); lia|].
    destruct (Z.eq_dec j 11) as [->|Hj11]; [change (24 + 44 + 81 = 149); lia|].
    destruct (Z.eq_dec j 12) as [->|Hj12]; [change (44 + 81 + 149 = 274); lia|].
    destruct (Z.eq_dec j 13) as [->|Hj13]; [change (81 + 149 + 274 = 504); lia|].
    destruct (Z.eq_dec j 14) as [->|Hj14]; [change (149 + 274 + 504 = 927); lia|].
    destruct (Z.eq_dec j 15) as [->|Hj15]; [change (274 + 504 + 927 = 1705); lia|].
    destruct (Z.eq_dec j 16) as [->|Hj16]; [change (504 + 927 + 1705 = 3136); lia|].
    destruct (Z.eq_dec j 17) as [->|Hj17]; [change (927 + 1705 + 3136 = 5768); lia|].
    destruct (Z.eq_dec j 18) as [->|Hj18]; [change (1705 + 3136 + 5768 = 10609); lia|].
    destruct (Z.eq_dec j 19) as [->|Hj19]; [change (3136 + 5768 + 10609 = 19513); lia|].
    destruct (Z.eq_dec j 20) as [->|Hj20]; [change (5768 + 10609 + 19513 = 35890); lia|].
    destruct (Z.eq_dec j 21) as [->|Hj21]; [change (10609 + 19513 + 35890 = 66012); lia|].
    destruct (Z.eq_dec j 22) as [->|Hj22]; [change (19513 + 35890 + 66012 = 121415); lia|].
    destruct (Z.eq_dec j 23) as [->|Hj23]; [change (35890 + 66012 + 121415 = 223317); lia|].
    destruct (Z.eq_dec j 24) as [->|Hj24]; [change (66012 + 121415 + 223317 = 410744); lia|].
    destruct (Z.eq_dec j 25) as [->|Hj25]; [change (121415 + 223317 + 410744 = 755476); lia|].
    destruct (Z.eq_dec j 26) as [->|Hj26]; [change (223317 + 410744 + 755476 = 1389537); lia|].
    destruct (Z.eq_dec j 27) as [->|Hj27]; [change (410744 + 755476 + 1389537 = 2555757); lia|].
    destruct (Z.eq_dec j 28) as [->|Hj28]; [change (755476 + 1389537 + 2555757 = 4700770); lia|].
    destruct (Z.eq_dec j 29) as [->|Hj29]; [change (1389537 + 2555757 + 4700770 = 8646064); lia|].
    destruct (Z.eq_dec j 30) as [->|Hj30]; [change (2555757 + 4700770 + 8646064 = 15902591); lia|].
    destruct (Z.eq_dec j 31) as [->|Hj31]; [change (4700770 + 8646064 + 15902591 = 29249425); lia|].
    destruct (Z.eq_dec j 32) as [->|Hj32]; [change (8646064 + 15902591 + 29249425 = 53798080); lia|].
    destruct (Z.eq_dec j 33) as [->|Hj33]; [change (15902591 + 29249425 + 53798080 = 98950096); lia|].
    destruct (Z.eq_dec j 34) as [->|Hj34]; [change (29249425 + 53798080 + 98950096 = 181997601); lia|].
    destruct (Z.eq_dec j 35) as [->|Hj35]; [change (53798080 + 98950096 + 181997601 = 334745777); lia|].
    destruct (Z.eq_dec j 36) as [->|Hj36]; [change (98950096 + 181997601 + 334745777 = 615693474); lia|].
    destruct (Z.eq_dec j 37) as [->|Hj37]; [change (181997601 + 334745777 + 615693474 = 1132436852); lia|].
    destruct (Z.eq_dec j 38) as [->|Hj38]; [change (334745777 + 615693474 + 1132436852 = 2082876103); lia|].
    destruct (Z.eq_dec j 39) as [->|Hj39]; [change (615693474 + 1132436852 + 2082876103 = 3831006429); lia|].
    destruct (Z.eq_dec j 40) as [->|Hj40]; [change (1132436852 + 2082876103 + 3831006429 = 7046319384); lia|].
    destruct (Z.eq_dec j 41) as [->|Hj41]; [change (2082876103 + 3831006429 + 7046319384 = 12960201916); lia|].
    destruct (Z.eq_dec j 42) as [->|Hj42]; [change (3831006429 + 7046319384 + 12960201916 = 23837527729); lia|].
    destruct (Z.eq_dec j 43) as [->|Hj43]; [change (7046319384 + 12960201916 + 23837527729 = 43844049029); lia|].
    destruct (Z.eq_dec j 44) as [->|Hj44]; [change (12960201916 + 23837527729 + 43844049029 = 80641778674); lia|].
    destruct (Z.eq_dec j 45) as [->|Hj45]; [change (23837527729 + 43844049029 + 80641778674 = 148323355432); lia|].
    destruct (Z.eq_dec j 46) as [->|Hj46]; [change (43844049029 + 80641778674 + 148323355432 = 272809183135); lia|].
    destruct (Z.eq_dec j 47) as [->|Hj47]; [change (80641778674 + 148323355432 + 272809183135 = 501774317241); lia|].
    destruct (Z.eq_dec j 48) as [->|Hj48]; [change (148323355432 + 272809183135 + 501774317241 = 922906855808); lia|].
    destruct (Z.eq_dec j 49) as [->|Hj49]; [change (272809183135 + 501774317241 + 922906855808 = 1697490356184); lia|].
    destruct (Z.eq_dec j 50) as [->|Hj50]; [change (501774317241 + 922906855808 + 1697490356184 = 3122171529233); lia|].
    destruct (Z.eq_dec j 51) as [->|Hj51]; [change (922906855808 + 1697490356184 + 3122171529233 = 5742568741225); lia|].
    destruct (Z.eq_dec j 52) as [->|Hj52]; [change (1697490356184 + 3122171529233 + 5742568741225 = 10562230626642); lia|].
    destruct (Z.eq_dec j 53) as [->|Hj53]; [change (3122171529233 + 5742568741225 + 10562230626642 = 19426970897100); lia|].
    destruct (Z.eq_dec j 54) as [->|Hj54]; [change (5742568741225 + 10562230626642 + 19426970897100 = 35731770264967); lia|].
    destruct (Z.eq_dec j 55) as [->|Hj55]; [change (10562230626642 + 19426970897100 + 35731770264967 = 65720971788709); lia|].
    destruct (Z.eq_dec j 56) as [->|Hj56]; [change (19426970897100 + 35731770264967 + 65720971788709 = 120879712950776); lia|].
    destruct (Z.eq_dec j 57) as [->|Hj57]; [change (35731770264967 + 65720971788709 + 120879712950776 = 222332455004452); lia|].
    destruct (Z.eq_dec j 58) as [->|Hj58]; [change (65720971788709 + 120879712950776 + 222332455004452 = 408933139743937); lia|].
    destruct (Z.eq_dec j 59) as [->|Hj59]; [change (120879712950776 + 222332455004452 + 408933139743937 = 752145307699165); lia|].
    destruct (Z.eq_dec j 60) as [->|Hj60]; [change (222332455004452 + 408933139743937 + 752145307699165 = 1383410902447554); lia|].
    destruct (Z.eq_dec j 61) as [->|Hj61]; [change (408933139743937 + 752145307699165 + 1383410902447554 = 2544489349890656); lia|].
    destruct (Z.eq_dec j 62) as [->|Hj62]; [change (752145307699165 + 1383410902447554 + 2544489349890656 = 4680045560037375); lia|].
    destruct (Z.eq_dec j 63) as [->|Hj63]; [change (1383410902447554 + 2544489349890656 + 4680045560037375 = 8607945812375585); lia|].
    destruct (Z.eq_dec j 64) as [->|Hj64]; [change (2544489349890656 + 4680045560037375 + 8607945812375585 = 15832480722303616); lia|].
    destruct (Z.eq_dec j 65) as [->|Hj65]; [change (4680045560037375 + 8607945812375585 + 15832480722303616 = 29120472094716576); lia|].
    destruct (Z.eq_dec j 66) as [->|Hj66]; [change (8607945812375585 + 15832480722303616 + 29120472094716576 = 53560898629395777); lia|].
    destruct (Z.eq_dec j 67) as [->|Hj67]; [change (15832480722303616 + 29120472094716576 + 53560898629395777 = 98513851446415969); lia|].
    destruct (Z.eq_dec j 68) as [->|Hj68]; [change (29120472094716576 + 53560898629395777 + 98513851446415969 = 181195222170528322); lia|].
    destruct (Z.eq_dec j 69) as [->|Hj69]; [change (53560898629395777 + 98513851446415969 + 181195222170528322 = 333269972246340068); lia|].
    destruct (Z.eq_dec j 70) as [->|Hj70]; [change (98513851446415969 + 181195222170528322 + 333269972246340068 = 612979045863284359); lia|].
    destruct (Z.eq_dec j 71) as [->|Hj71]; [change (181195222170528322 + 333269972246340068 + 612979045863284359 = 1127444240280152749); lia|].
    destruct (Z.eq_dec j 72) as [->|Hj72]; [change (333269972246340068 + 612979045863284359 + 1127444240280152749 = 2073693258389777176); lia|].
    destruct (Z.eq_dec j 73) as [->|Hj73]; [change (612979045863284359 + 1127444240280152749 + 2073693258389777176 = 3814116544533214284); lia|].
    destruct (Z.eq_dec j 74) as [->|Hj74]; [change (1127444240280152749 + 2073693258389777176 + 3814116544533214284 = 7015254043203144209); lia|].
    destruct (Z.eq_dec j 75) as [->|Hj75]; [change (2073693258389777176 + 3814116544533214284 + 7015254043203144209 = 12903063846126135669); lia|].
    destruct (Z.eq_dec j 76) as [->|Hj76]; [change (3814116544533214284 + 7015254043203144209 + 12903063846126135669 = 23732434433862494162); lia|].
    destruct (Z.eq_dec j 77) as [->|Hj77]; [change (7015254043203144209 + 12903063846126135669 + 23732434433862494162 = 43650752323191774040); lia|].
    destruct (Z.eq_dec j 78) as [->|Hj78]; [change (12903063846126135669 + 23732434433862494162 + 43650752323191774040 = 80286250603180403871); lia|].
    destruct (Z.eq_dec j 79) as [->|Hj79]; [change (23732434433862494162 + 43650752323191774040 + 80286250603180403871 = 147669437360234672073); lia|].
    destruct (Z.eq_dec j 80) as [->|Hj80]; [change (43650752323191774040 + 80286250603180403871 + 147669437360234672073 = 271606440286606849984); lia|].
    destruct (Z.eq_dec j 81) as [->|Hj81]; [change (80286250603180403871 + 147669437360234672073 + 271606440286606849984 = 499562128250021925928); lia|].
    destruct (Z.eq_dec j 82) as [->|Hj82]; [change (147669437360234672073 + 271606440286606849984 + 499562128250021925928 = 918838005896863447985); lia|].
    destruct (Z.eq_dec j 83) as [->|Hj83]; [change (271606440286606849984 + 499562128250021925928 + 918838005896863447985 = 1690006574433492223897); lia|].
    destruct (Z.eq_dec j 84) as [->|Hj84]; [change (499562128250021925928 + 918838005896863447985 + 1690006574433492223897 = 3108406708580377597810); lia|].
    destruct (Z.eq_dec j 85) as [->|Hj85]; [change (918838005896863447985 + 1690006574433492223897 + 3108406708580377597810 = 5717251288910733269692); lia|].
    destruct (Z.eq_dec j 86) as [->|Hj86]; [change (1690006574433492223897 + 3108406708580377597810 + 5717251288910733269692 = 10515664571924603091399); lia|].
    destruct (Z.eq_dec j 87) as [->|Hj87]; [change (3108406708580377597810 + 5717251288910733269692 + 10515664571924603091399 = 19341322569415713958901); lia|].
    destruct (Z.eq_dec j 88) as [->|Hj88]; [change (5717251288910733269692 + 10515664571924603091399 + 19341322569415713958901 = 35574238430251050319992); lia|].
    destruct (Z.eq_dec j 89) as [->|Hj89]; [change (10515664571924603091399 + 19341322569415713958901 + 35574238430251050319992 = 65431225571591367370292); lia|].
    destruct (Z.eq_dec j 90) as [->|Hj90]; [change (19341322569415713958901 + 35574238430251050319992 + 65431225571591367370292 = 120346786571258131649185); lia|].
    destruct (Z.eq_dec j 91) as [->|Hj91]; [change (35574238430251050319992 + 65431225571591367370292 + 120346786571258131649185 = 221352250573100549339469); lia|].
    destruct (Z.eq_dec j 92) as [->|Hj92]; [change (65431225571591367370292 + 120346786571258131649185 + 221352250573100549339469 = 407130262715950048358946); lia|].
    destruct (Z.eq_dec j 93) as [->|Hj93]; [change (120346786571258131649185 + 221352250573100549339469 + 407130262715950048358946 = 748829299860308729347600); lia|].
    destruct (Z.eq_dec j 94) as [->|Hj94]; [change (221352250573100549339469 + 407130262715950048358946 + 748829299860308729347600 = 1377311813149359327046015); lia|].
    destruct (Z.eq_dec j 95) as [->|Hj95]; [change (407130262715950048358946 + 748829299860308729347600 + 1377311813149359327046015 = 2533271375725618104752561); lia|].
    destruct (Z.eq_dec j 96) as [->|Hj96]; [change (748829299860308729347600 + 1377311813149359327046015 + 2533271375725618104752561 = 4659412488735286161146176); lia|].
    destruct (Z.eq_dec j 97) as [->|Hj97]; [change (1377311813149359327046015 + 2533271375725618104752561 + 4659412488735286161146176 = 8569995677610263592944752); lia|].
    destruct (Z.eq_dec j 98) as [->|Hj98]; [change (2533271375725618104752561 + 4659412488735286161146176 + 8569995677610263592944752 = 15762679542071167858843489); lia|].
    destruct (Z.eq_dec j 99) as [->|Hj99]; [change (4659412488735286161146176 + 8569995677610263592944752 + 15762679542071167858843489 = 28992087708416717612934417); lia|].
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      subst a b c.
      apply Hrec_all.
      lia.
    + dump_pre_spatial.
      subst a b c.
      apply Hrec_all.
      lia.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_3_2 : p063_fibfib_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      subst i a b c.
      vm_compute.
      reflexivity.
    + dump_pre_spatial.
      subst i a b c.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_4 : p063_fibfib_entail_wit_4.
Proof.
  pre_process.
  Right.
  Exists next_2.
  split_pure_spatial.
  - cancel (((&( "next" ))) # Int |-> next_2).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace ((i + 1) - 3) with (i - 2) by lia.
      assumption.
    + dump_pre_spatial.
      replace ((i + 1) - 2) with (i - 1) by lia.
      assumption.
    + dump_pre_spatial.
      replace ((i + 1) - 1) with i by lia.
      assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace ((i + 1) - 1) with i by lia.
      assumption.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_5 : p063_fibfib_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hi : i = n_pre + 1) by lia.
      subst i.
      replace (n_pre - 2) with ((n_pre + 1) - 3) by lia.
      assumption.
    + dump_pre_spatial.
      assert (Hi : i = n_pre + 1) by lia.
      subst i.
      replace (n_pre - 1) with ((n_pre + 1) - 2) by lia.
      assumption.
    + dump_pre_spatial.
      assert (Hi : i = n_pre + 1) by lia.
      subst i.
      replace n_pre with ((n_pre + 1) - 1) by lia.
      assumption.
    + dump_pre_spatial.
      assert (Hi : i = n_pre + 1) by lia.
      subst i.
      replace n_pre with ((n_pre + 1) - 1) by lia.
      assumption.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split; lia.
Qed.

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + subst n_pre. vm_compute. reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + subst n_pre. vm_compute. reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + subst n_pre. vm_compute. reflexivity.
Qed.
