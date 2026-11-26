#!/usr/bin/env python3
"""Remove only one runner-owned mirror and, optionally, its output workspace."""
from pathlib import Path
import argparse
import re
import shutil
from qcp_toolchain import REPO_ROOT, qcp_root


def _remove(path: Path, boundary: Path) -> int:
    resolved, base = path.resolve(), boundary.resolve()
    if resolved == base or not resolved.is_relative_to(base):
        raise ValueError(f'refusing cleanup outside workspace boundary: {path}')
    if path.is_symlink():
        raise ValueError(f'refusing symlink workspace cleanup: {path}')
    if path.is_dir():
        shutil.rmtree(path)
        return 1
    if path.exists():
        path.unlink()
        return 1
    return 0


def cleanup_mirror(name: str) -> int:
    if not re.fullmatch(r'(?:verify|proof|contract|eval|pipeline)_[A-Za-z0-9_]+', name):
        raise ValueError(f'invalid runner workspace name: {name}')
    root = qcp_root()
    count = 0
    for relative in ['QCP_examples/CAV', '.tmp/QCP_examples/CAV', 'Rocq/examples/CAV',
                     '.tmp/Rocq/examples/CAV', 'Rocq/_cav_locks', '.tmp/Rocq/_cav_locks']:
        boundary = root / relative
        count += _remove(boundary / name, boundary)
    count += _remove(REPO_ROOT / 'annotated' / (name + '.c'), REPO_ROOT / 'annotated')
    return count


def cleanup_workspace(path: Path) -> int:
    output = REPO_ROOT / 'output'
    if path.resolve().parent != output.resolve():
        raise ValueError(f'only immediate runner output workspaces may be removed: {path}')
    count = cleanup_mirror(path.name)
    return count + _remove(path, output)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('workspace', type=Path)
    args = parser.parse_args()
    try:
        print(f'Cleaned {cleanup_workspace(args.workspace)} workspace paths')
    except ValueError as error:
        parser.error(str(error))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
