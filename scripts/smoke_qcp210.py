#!/usr/bin/env python3
"""Exercise QCP staging and fresh Rocq replay with explicit reference fixtures.

No agent is invoked. These checks validate runner plumbing, not model success.
Original programs, contracts, references and historical results are read-only.
"""
from pathlib import Path
import argparse
import datetime
import json
import shutil
import subprocess
import tempfile
import time
import run_verify as rv
import qcp_toolchain
from check_environment import check_environment
from cleanup_qcp_workspace import cleanup_mirror


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all-vcg',action='store_true',help='Check all 140 reference annotations')
    parser.add_argument('--problem',action='append',help='Task name; repeatable')
    parser.add_argument('--report',type=Path,help='JSON output; contains fixture checks only')
    args=parser.parse_args()
    environment=check_environment()
    if not environment['passed']:
        print(json.dumps(environment,indent=2));return 2
    root=qcp_toolchain.REPO_ROOT
    manifest=json.loads((root/'doc/verification/qcp210/manifest.json').read_text())
    known={case['name'] for case in manifest['cases']}
    replay=set(args.problem or ['p088_sort_array','p114_minSubArraySum','p117_select_words'])
    if replay-known:parser.error('unknown tasks: '+', '.join(sorted(replay-known)))
    selected=known if args.all_vcg else replay
    rows=[]
    with tempfile.TemporaryDirectory(prefix='cav_qcp210_smoke_') as temporary:
        stamp=datetime.datetime.now().strftime('%Y%m%d_%H%M%S%f')
        for name in sorted(selected):
            workspace=Path(temporary)/('verify_'+stamp+'_'+name)
            workspace.mkdir()
            source=root/'input/humaneval'/(name+'.c')
            reference=root/'annotated_input/humaneval'/(name+'.c')
            annotated=workspace/(workspace.name+'.c')
            shutil.copy2(reference,annotated)
            spec=rv.paired_input_v(source)
            start=time.monotonic()
            try:
                stage=rv.stage_qcp_mirror_for_agent(workspace,source,spec,annotated,name)
                case=stage['qcp_examples_dir']
                cmd=qcp_toolchain.symexec_command(stage['qcp_annotated'],case,name,'SimpleC.EE.CAV.'+workspace.name)
                proc=subprocess.run(cmd,cwd=rv.QCP_ROOT,capture_output=True,text=True,timeout=180)
                if proc.returncode:
                    rows.append({'task':name,'stage':'VCG','passed':False,'diagnostic':(proc.stdout+proc.stderr)[-2000:]})
                    continue
                if name not in replay:
                    rows.append({'task':name,'stage':'VCG','passed':True})
                    continue
                generated=workspace/'coq/generated';generated.mkdir(parents=True)
                for file in case.glob('*.v'):shutil.copy2(file,generated/file.name)
                # Explicitly trusted integration fixtures, never supplied to evaluated agents.
                for file in (root/'ground_truth'/name).glob('*.v'):
                    if file.name==name+'_proof_manual.v' or (
                        file.name not in rv.standard_generated_v_names(name) and file.name!=name+'.v'
                        and 'strategy' not in file.name and file.name!='gt_long_array.v'):
                        shutil.copy2(file,generated/file.name)
                passed,log=rv.compile_generated_via_qcp_mirror(workspace,name,source,spec,reference,timeout_seconds=180)
                row={'task':name,'stage':'fresh VCG/artifact audit/Rocq','passed':passed,
                     'seconds':round(time.monotonic()-start,2)}
                if not passed:row['diagnostic']='\n'.join(log)[-3000:]
                rows.append(row)
            except (OSError,subprocess.TimeoutExpired) as error:
                rows.append({'task':name,'passed':False,'diagnostic':str(error)})
            finally:
                cleanup_mirror(workspace.name)
            if len(rows)%20==0:print(f'Checked {len(rows)}/{len(selected)}',flush=True)
    result={'schema_version':'cav-qcp210-smoke/v1','fixture_checks':rows,
            'passed':bool(rows) and all(row['passed'] for row in rows),'model_calls':0}
    if args.report:
        args.report.parent.mkdir(parents=True,exist_ok=True)
        args.report.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
    return 0 if result['passed'] else 1


if __name__=='__main__':raise SystemExit(main())
