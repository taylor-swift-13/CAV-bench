#!/usr/bin/env python3
"""List missing completed attempts without reading or rewriting paper statistics.

A completed failure or timeout is an attempt too. This is a scheduling queue,
not a success-rate estimator; the runner performs acceptance and proof audits.
"""
from pathlib import Path
import argparse
import re


def completed_tasks(directory: Path) -> set[str]:
    completed = set()
    for workspace in directory.glob('verify_*'):
        match = re.fullmatch(r'verify_[0-9]{8}_[0-9]{6}[0-9a-z]*_(.+)', workspace.name)
        metrics = workspace / 'logs/metrics.md'
        if not match or not metrics.is_file():
            continue
        text = metrics.read_text(errors='replace')
        ended = re.search(r'^- End time:\s*`([^`]+)`', text, re.M)
        result = re.search(r'^Final Result:\s*\S+', text, re.M)
        status = re.search(r'^- Status:\s*`([^`]+)`', text, re.M)
        if ended and (result or status):
            completed.add(match.group(1))
    return completed


def missing_attempts(root: Path, dataset: str, models: list[str]):
    tasks = {path.stem for path in (root / 'input' / dataset).glob('*.c')}
    if dataset == 'humaneval':
        tasks &= {path.name for path in (root / 'ground_truth').glob('p*') if path.is_dir()}
    if not tasks:
        raise ValueError(f'no active tasks in {root / "input" / dataset}')
    queues = [(model, iter(sorted(tasks - completed_tasks(root / 'results/claude' / model / 'api'))))
              for model in models]
    while queues:
        remaining = []
        for model, queue in queues:
            task = next(queue, None)
            if task is not None:
                yield f'qcp-2.1.0|{root}|{model}|{task}'
                remaining.append((model, queue))
        queues = remaining


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--dataset', default='humaneval')
    parser.add_argument('--model', action='append')
    args = parser.parse_args()
    try:
        for row in missing_attempts(args.root.resolve(), args.dataset,
                                    args.model or ['deepseek-v4-pro', 'glm-5.2']):
            print(row)
    except ValueError as error:
        parser.error(str(error))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
