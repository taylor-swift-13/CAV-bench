# Verify Metrics

- Stage: `verify`
- Status: `Success`
- Attempts: `0`
- Last agent exit code: `0`
- Start time: `2026-07-20 20:28:59 +0800`
- End time: `2026-07-20 20:29:03 +0800`
- Wall-clock time (seconds): `3.38`
- Agent: `deterministic-fast-path`
- Model: `gpt-5.4`
- Reasoning effort: `medium`
- Input C: `/home/yangfp/CAV/2.0.4/CAV-bench/mid/humaneval/p060_sum_to_n.c`
- Input V: `<not provided>`
- Annotated C snapshot: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_202517v_p060_sum_to_n/annotated/verify_20260720_202517v_p060_sum_to_n.c`
- Annotated C global cleanup: `deleted /home/yangfp/CAV/2.0.4/CAV-bench/annotated/verify_20260720_202517v_p060_sum_to_n.c`
- Prompt file: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_202517v_p060_sum_to_n/logs/deterministic_fast_path_prompt.txt`
- Agent stdout: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_202517v_p060_sum_to_n/logs/deterministic_fast_path_stdout.log`
- Agent stdout timeline: `<not recorded>`
- Agent stderr: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_202517v_p060_sum_to_n/logs/deterministic_fast_path_stderr.log`
- Agent last message: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_202517v_p060_sum_to_n/logs/deterministic_fast_path_last_message.txt`
- Approx prompt tokens: `8`
- Approx last-message tokens: `6`
- Annotation↔proof cycles (symexec runs): `1`
- Annotation phase time (estimated seconds): `0.7`
- Proof phase time (estimated seconds): `3.3`
  - initial annotation (run start → 1st symexec): `0.7s`
  - cycle 1: symexec, then `3.3s` proving/edit before next
- Experience updates: none
Final Result: Success
