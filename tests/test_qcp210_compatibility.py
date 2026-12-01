from pathlib import Path
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'scripts'))
import agent_config
import cleanup_qcp_workspace as cleanup
import list_missing_attempts as attempts
import run_verify as verify


class CompatibilityTests(unittest.TestCase):
    def test_kimi_uv_entry_without_path_activation(self):
        with tempfile.TemporaryDirectory() as temporary:
            home=Path(temporary)
            binary=home/'.local/share/uv/tools/kimi-cli/bin/kimi-cli'
            binary.parent.mkdir(parents=True)
            binary.write_text('#!/bin/sh\nexit 0\n');binary.chmod(0o755)
            with patch.object(agent_config.Path,'home',return_value=home),patch.object(agent_config.shutil,'which',return_value=None):
                self.assertEqual(agent_config.Config({}).bin('kimicode','kimi'),str(binary))

    def test_kimi_custom_binary_override_is_preserved(self):
        configured=agent_config.Config({'bins':{'kimicode':'/custom/selected/kimi'}})
        self.assertEqual(configured.bin('kimicode','kimi'),'/custom/selected/kimi')

    def test_transitive_header_spec_is_staged(self):
        with tempfile.TemporaryDirectory() as temporary:
            root=Path(temporary)
            (root/'case.c').write_text('#include "outer.h"\n')
            (root/'outer.h').write_text('#include "inner.h"\n')
            (root/'inner.h').write_text('/*@ Import Coq Require Import custom_memory */\n')
            (root/'custom_memory.v').write_text('Definition tag := 0.\n')
            self.assertEqual([p.name for p in verify.original_v_dependency_closure(root/'case.c',None)],
                             ['custom_memory.v'])

    def test_strategy_companions_are_scoped_to_the_input(self):
        inputs = verify.REPO_ROOT / "input" / "humaneval"
        self.assertEqual(verify.local_strategy_v_sources(inputs / "p053_add.c", inputs), [])
        required = verify.local_strategy_v_sources(inputs / "p114_minSubArraySum.c", inputs)
        self.assertEqual({path.name for path in required}, {
            "long_array_strategy_goal.v", "long_array_strategy_proof.v",
            "long_array_strategy_goal_check.v",
        })

    def test_proof_import_rebinding_does_not_shadow_spec(self):
        with tempfile.TemporaryDirectory() as temporary:
            root=Path(temporary)
            for name in ['helper','fixed_spec']:(root/(name+'.v')).write_text('')
            manual=root/'case_proof_manual.v'
            manual.write_text('Require Import fixed_spec helper.\nFrom SimpleC.EE.CAV.old Require Import case_proof_auto.\n')
            verify.canonicalize_manual_goal_import(manual,'case','SimpleC.EE.CAV.current',{'fixed_spec'})
            text=manual.read_text()
            self.assertIn('Require Import fixed_spec.',text)
            self.assertNotIn('From SimpleC.EE.CAV.current Require Import fixed_spec',text)
            self.assertIn('From SimpleC.EE.CAV.current Require Import helper.',text)
            self.assertIn('From SimpleC.EE.CAV.current Require Import case_proof_auto.',text)

    def test_completed_failures_and_timeouts_are_not_rescheduled(self):
        with tempfile.TemporaryDirectory() as temporary:
            root=Path(temporary)
            for index,status in enumerate(['Success','Fail','Timeout','Incomplete']):
                directory=root/f'verify_20261127_12000{index}_task{index}'/'logs'
                directory.mkdir(parents=True)
                text=f'- Status: `{status}`\nFinal Result: {status}\n'
                if status!='Incomplete':text+='- End time: `2026-11-27 12:00:00 +0800`\n'
                (directory/'metrics.md').write_text(text)
            self.assertEqual(attempts.completed_tasks(root),{'task0','task1','task2'})

    def test_cleanup_respects_external_qcp_and_keeps_neighbors(self):
        with tempfile.TemporaryDirectory() as temporary:
            root=Path(temporary);repo=root/'repo';qcp=root/'external-qcp'
            workspace=repo/'output/verify_smoke_case';workspace.mkdir(parents=True)
            selected=qcp/'Rocq/examples/CAV/verify_smoke_case';selected.mkdir(parents=True)
            neighbor=qcp/'Rocq/examples/CAV/verify_other_case';neighbor.mkdir()
            with patch.object(cleanup,'REPO_ROOT',repo),patch.dict(os.environ,{'QCP_ROOT':str(qcp)}):
                cleanup.cleanup_workspace(workspace)
                self.assertFalse(selected.exists());self.assertFalse(workspace.exists())
                self.assertTrue(neighbor.exists())
                with self.assertRaises(ValueError):cleanup.cleanup_workspace(repo/'results/verify_other_case')
                with self.assertRaises(ValueError):cleanup.cleanup_mirror('../outside')

    def test_cleanup_rejects_symlink_escape(self):
        with tempfile.TemporaryDirectory() as temporary:
            root=Path(temporary);repo=root/'repo';qcp=root/'external-qcp';outside=root/'outside'
            outside.mkdir();workspace=repo/'output/verify_smoke_case';workspace.mkdir(parents=True)
            mirror=qcp/'Rocq/examples/CAV/verify_smoke_case';mirror.parent.mkdir(parents=True)
            mirror.symlink_to(outside,target_is_directory=True)
            with patch.object(cleanup,'REPO_ROOT',repo),patch.dict(os.environ,{'QCP_ROOT':str(qcp)}):
                with self.assertRaises(ValueError):cleanup.cleanup_workspace(workspace)
            self.assertTrue(outside.exists())


if __name__=='__main__':unittest.main()
