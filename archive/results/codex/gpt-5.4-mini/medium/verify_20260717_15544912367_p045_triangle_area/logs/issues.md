# Issues

- Generated VC files were missing at the start of the run, so I regenerated them with the case's canonical `symexec` command.
- The first manual proof attempt used `pre_process.` and then tried to continue, but that tactic already discharged the entailment goal. I trimmed the proof to the minimal accepted shape and recompiled successfully.

