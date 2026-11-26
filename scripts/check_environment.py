#!/usr/bin/env python3
"""Check the pinned QCP/Rocq installation without invoking a model."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from qcp_toolchain import qcp_root
from coq_runner import coqc_bin

PIN = '8ed089eb91746e14ab04ad99eb97e29effa4ecc6'


def check_environment():
    root=qcp_root()
    rows=[]
    for relative in ['linux-binary/symexec', 'Rocq/SeparationLogic/SeparationLogic.vo',
                     'Rocq/examples/QCP_demos_LLM/int_array_strategy_proof.vo',
                     '.agents/skills/annotation-filling/SKILL.md']:
        path=root/relative
        passed=path.is_file() and (not relative.startswith('linux-binary/') or os.access(path, os.X_OK))
        rows.append({'check':relative,'passed':passed})
    try:
        proc=subprocess.run(['git','-C',str(root),'rev-parse','HEAD'],capture_output=True,text=True,timeout=10)
        rows.append({'check':'QCP-v2.1.0 commit','passed':proc.returncode==0 and proc.stdout.strip()==PIN,
                     'actual':proc.stdout.strip()})
    except (OSError,subprocess.TimeoutExpired) as error:
        rows.append({'check':'QCP-v2.1.0 commit','passed':False,'detail':str(error)})
    try:
        proc=subprocess.run([coqc_bin(),'--version'],capture_output=True,text=True,timeout=10)
        version=(proc.stdout+proc.stderr).strip()
        rows.append({'check':'Coq 8.20.x','passed':proc.returncode==0 and '8.20.' in version,
                     'actual':version.splitlines()[0] if version else ''})
    except (OSError,subprocess.TimeoutExpired) as error:
        rows.append({'check':'Coq 8.20.x','passed':False,'detail':str(error)})
    return {'qcp_root':str(root),'passed':all(row['passed'] for row in rows),'checks':rows}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json',action='store_true')
    args=parser.parse_args()
    result=check_environment()
    if args.json:
        print(json.dumps(result,indent=2))
    else:
        print('QCP root:',result['qcp_root'])
        for row in result['checks']:print(('PASS' if row['passed'] else 'FAIL')+': '+row['check'])
        if not result['passed']:
            print('Initialize the pinned submodule, build its Rocq libraries, and select Coq 8.20.x. '
                  'An existing installation can be selected with QCP_ROOT and COQC.')
    return 0 if result['passed'] else 1


if __name__=='__main__':
    raise SystemExit(main())
