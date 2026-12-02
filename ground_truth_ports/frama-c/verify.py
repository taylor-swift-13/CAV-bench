#!/usr/bin/env python3
"""Replay Frama-C/WP reference cases with RTE checks and fresh proof sessions."""
import argparse
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MARKER = b"(* Why3 goal *)\nTheorem wp_goal :"
FORBIDDEN = re.compile(rb"\b(admit|admitted|abort|axioms?|parameters?|abstract_no_check|exact_no_check|vm_cast_no_check|native_cast_no_check)\b", re.I)


def command(argv, cwd, timeout=300):
    result = subprocess.run(argv, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout)
    if result.returncode:
        raise RuntimeError(shlex.join(map(str, argv)) + "\n" + result.stdout)
    return result.stdout


def replay(case, timeout=300):
    src = case/(case.name+".c")
    proofs = {f.name:f for f in case.glob("*.v")}
    with tempfile.TemporaryDirectory(prefix="gt-wp-") as tmp:
        work = Path(tmp)
        wp = ["frama-c", "-wp", "-wp-rte", "-wp-par", "3", "-wp-timeout", "12",
              "-wp-cache", "none", "-wp-session", str(work/"session")]
        output = command(wp+["-wp-prover","alt-ergo,z3","-wp-report-json","report.json",src],work,timeout)
        goals = json.loads((work/"report.json").read_text())
        if not goals or not any("_ensures" in g["goal"] for g in goals):
            raise ValueError("Missing WP postcondition goals")
        pending = {g["goal"].removeprefix("typed_")+".v" for g in goals if not g["passed"]}
        if pending - proofs.keys():
            raise ValueError("Missing proofs for "+", ".join(sorted(pending-proofs.keys()))+"\n"+output)
        if proofs:
            lib = Path(os.environ["WHY3_COQ_LIB"]).resolve()
            if not (lib/"BuiltIn.vo").is_file():
                raise ValueError("WHY3_COQ_LIB must name a compiled Why3 Coq library")
            compiler = shutil.which(os.getenv("COQC","coqc"))
            if compiler is None:
                raise ValueError("coqc unavailable")
            top = Path(compiler).with_name("coqtop")
            version = command([top,"-print-version"],work).split()[0]
            args = ["-R",str(lib),"Why3"]
            support = case/"proof_lib"
            if support.is_dir():
                for f in sorted(support.glob("*.v")):
                    shutil.copyfile(f,work/f.name)
                    output += command([compiler,*args,f.name],work,timeout)
            config = work/"coq.conf"
            invocation = " ".join(json.dumps(arg.replace("%","%%")) for arg in [str(top),"-batch",*args])+" -l %f"
            config.write_text('[prover]\nname = "Coq"\nversion = '+json.dumps(version)+
                '\nshortcut = "coq"\ndriver = "coq"\ncommand = '+json.dumps(invocation)+
                '\neditor = "coqide"\nin_place = false\ninteractive = true\n')
            output += "\n" + command(wp+["-wp-why3-extra-config",config,"-wp-prover","coq",
                                         "-wp-interactive","update",src],work,timeout)
            for name, file in sorted(proofs.items()):
                generated=(work/"session/interactive"/name).read_bytes()
                if generated.count(MARKER)!=1:
                    raise ValueError("Unexpected Why3 header in "+name)
                opening=re.search(rb"^Proof\.[ \t]*$",generated[generated.index(MARKER):],re.M)
                if opening is None:
                    raise ValueError("Missing theorem proof in "+name)
                head=generated[:generated.index(MARKER)+opening.end()]
                saved=file.read_bytes()
                if not saved.startswith(head):
                    raise ValueError("Saved statement differs from fresh WP goal: "+name)
                body=saved[len(head):]
                if FORBIDDEN.search(body) or not re.fullmatch(
                        rb"(?:(?!\b(?:Qed|Defined|Save)\s*\.).)*\b(?:Qed|Defined)\s*\.\s*",body,re.S):
                    raise ValueError("Incomplete or unchecked proof: "+name)
                (work/name).write_bytes(saved+b"\nCheck wp_goal.\n")
                output += "\n"+name+"\n"+command([compiler,*args,name],work,timeout)
                if not (work/Path(name).with_suffix(".vo")).is_file():
                    raise ValueError("Missing compiled proof: "+name)
        return output+f"\nVerified all {len(goals)} WP report goals, {len(pending)} via Coq; replayed {len(proofs)} saved Coq proofs.\n"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tasks",nargs="*",help="task directory names; defaults to every case")
    parser.add_argument("--timeout",type=int,default=300,help="seconds per tool invocation")
    args=parser.parse_args()
    cases={p.name:p for p in ROOT.glob("p[0-9][0-9][0-9]_*") if p.is_dir()}
    names=args.tasks or sorted(cases)
    if set(names)-set(cases):
        parser.error("unknown task")
    for name in names:
        print(replay(cases[name],args.timeout),end="")

if __name__=="__main__":
    main()

