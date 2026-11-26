"""Shared locations and symexec arguments for the pinned QCP toolchain."""
from pathlib import Path
import os

REPO_ROOT = Path(__file__).resolve().parents[1]


def qcp_root() -> Path:
    path = Path(os.environ.get('QCP_ROOT', str(REPO_ROOT / 'QualifiedCProgramming'))).expanduser()
    return (path if path.is_absolute() else REPO_ROOT / path).resolve()


def symexec_command(input_c: Path, output_dir: Path, function: str, logic_path: str) -> list[str]:
    root = qcp_root()
    source = Path(input_c).resolve()
    output = Path(output_dir).resolve()
    args = [
        os.environ.get('SYMEXEC', str(root / 'linux-binary/symexec')),
        f'--goal-file={output / (function + "_goal.v")}',
        f'--proof-auto-file={output / (function + "_proof_auto.v")}',
        f'--proof-manual-file={output / (function + "_proof_manual.v")}',
        f'--coq-logic-path={logic_path}',
    ]
    for relative, prefix in [('QCP_examples/stdlib', 'SimpleC.StdLib'),
                             ('QCP_examples/QCP_demos_LLM', 'SimpleC.EE.QCP_demos_LLM')]:
        directory = str(root / relative) + '/'
        args.extend(['-I' + directory, '-slp', directory, prefix])
    if any(source.parent.glob('*.strategies')):
        args.extend(['-slp', str(source.parent) + '/', logic_path])
    return [*args, f'--input-file={source}', '--no-exec-info']
