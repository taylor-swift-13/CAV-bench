#!/usr/bin/env python3
"""Deterministically judge whether a generated verify workspace passes.

The checker does not run an agent and does not trust metrics.md.  It reuses the
runner-side final checks:

1. source/proof artifact audit;
2. fresh symexec regeneration for symexec-owned artifacts;
3. coqc compilation of deps, goal, proof_auto, proof_manual, and goal_check.

By default the input workspace is not modified.  The script copies only the
minimal artifacts needed for judging into a temporary workspace and runs the
check there.  Use --in-place only when you explicitly want audit logs written
back under the input workspace.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
from typing import Any, Iterable


SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

import check_verify_audit  # noqa: E402
import run_verify  # noqa: E402


WORKSPACE_RE = re.compile(r"^verify_\d{8}_\d+_(?P<case>[A-Za-z0-9_]+)$")
METRICS_PATH_RE = re.compile(r"^-\s+(?P<label>Input [CV]):\s+`(?P<path>[^`]+)`\s*$")


class WorkspaceError(RuntimeError):
    pass


def one_or_error(paths: Iterable[Path], label: str) -> Path:
    items = sorted(paths)
    if len(items) == 1:
        return items[0]
    if not items:
        raise WorkspaceError(f"missing {label}")
    raise WorkspaceError(f"ambiguous {label}: " + ",".join(str(path) for path in items))


def infer_case_name(workspace: Path) -> str:
    match = WORKSPACE_RE.match(workspace.name)
    if match:
        return match.group("case")

    original_dir = workspace / "original"
    if original_dir.exists():
        c_files = sorted(original_dir.glob("*.c"))
        if len(c_files) == 1:
            return c_files[0].stem

    manuals = sorted((workspace / "coq" / "generated").glob("*_proof_manual.v"))
    if len(manuals) == 1:
        return manuals[0].name[: -len("_proof_manual.v")]

    raise WorkspaceError(
        "cannot infer case name; expected verify_YYYYMMDD_TIMESTAMP_<case> "
        "workspace name, a unique original/*.c, or a unique *_proof_manual.v"
    )


def infer_original_c(workspace: Path, case: str) -> Path:
    original_dir = workspace / "original"
    preferred = original_dir / f"{case}.c"
    if preferred.exists():
        return preferred
    return one_or_error(original_dir.glob("*.c"), "original C under original/*.c")


def infer_original_v(workspace: Path, case: str, input_c: Path) -> Path | None:
    original_dir = workspace / "original"
    for preferred in (original_dir / f"{case}.v", original_dir / f"{input_c.stem}.v"):
        if preferred.exists():
            return preferred

    v_files = sorted(original_dir.glob("*.v"))
    if not v_files:
        return None
    if len(v_files) == 1:
        return v_files[0]
    raise WorkspaceError(
        "ambiguous original V under original/*.v; expected "
        f"{case}.v or {input_c.stem}.v"
    )


def infer_annotated_c(workspace: Path, case: str) -> Path:
    annotated_dir = workspace / "annotated"
    for preferred in (annotated_dir / f"{workspace.name}.c", annotated_dir / f"{case}.c"):
        if preferred.exists():
            return preferred
    return one_or_error(annotated_dir.glob("*.c"), "annotated C under annotated/*.c")


def infer_function_name(workspace: Path, case: str) -> str:
    generated_dir = workspace / "coq" / "generated"
    preferred = generated_dir / f"{case}_proof_manual.v"
    if preferred.exists():
        return case
    manuals = sorted(generated_dir.glob("*_proof_manual.v"))
    if len(manuals) == 1:
        return manuals[0].name[: -len("_proof_manual.v")]
    return case


def metrics_input_paths(workspace: Path) -> tuple[Path | None, Path | None]:
    metrics = workspace / "logs" / "metrics.md"
    if not metrics.exists():
        return None, None

    found: dict[str, Path | None] = {"Input C": None, "Input V": None}
    for line in metrics.read_text(encoding="utf-8", errors="replace").splitlines():
        match = METRICS_PATH_RE.match(line.strip())
        if not match:
            continue
        raw_path = match.group("path")
        if raw_path.startswith("<"):
            continue
        path = Path(raw_path)
        if path.exists():
            found[match.group("label")] = path.resolve()
    return found["Input C"], found["Input V"]


def copy_artifact_subset(source: Path, target_root: Path) -> Path:
    target = target_root / source.name
    target.mkdir(parents=True, exist_ok=False)

    for dirname in ("original", "annotated"):
        source_dir = source / dirname
        if source_dir.exists():
            shutil.copytree(source_dir, target / dirname, symlinks=True)

    source_generated = source / "coq" / "generated"
    if source_generated.exists():
        target_generated = target / "coq" / "generated"
        target_generated.mkdir(parents=True, exist_ok=True)
        for path in sorted(source_generated.iterdir()):
            if path.is_file() and path.suffix == ".v":
                shutil.copy2(path, target_generated / path.name)

    (target / "logs").mkdir(parents=True, exist_ok=True)
    return target


def proof_artifact_check(
    *,
    workspace_path: Path,
    function_name: str,
    input_path: Path,
    input_v_path: Path | None,
    annotated_c_path: Path,
    timeout_seconds: int,
) -> tuple[bool, str]:
    generated_dir = workspace_path / "coq" / "generated"
    manual_path = generated_dir / f"{function_name}_proof_manual.v"
    if not manual_path.exists():
        return False, f"missing_generated_files:{manual_path}"

    if run_verify.proof_manual_has_obligations(generated_dir, function_name):
        return False, f"proof_manual_has_obligations:{manual_path}"

    ok, compile_logs = run_verify.compile_generated_via_qcp_mirror(
        workspace_path,
        function_name,
        input_path,
        input_v_path,
        annotated_c_path,
        timeout_seconds=timeout_seconds,
    )
    log_path = workspace_path / "logs" / "audit_check_coqc.log"
    log_path.parent.mkdir(parents=True, exist_ok=True)
    log_path.write_text("\n\n".join(compile_logs) + "\n", encoding="utf-8")
    if not ok:
        return False, f"audit_check_coqc_failed:{log_path}"

    return True, f"audit_check_success:{log_path}"


def deterministic_check(
    workspace: Path,
    timeout_seconds: int,
    *,
    metrics_input_c: Path | None = None,
    metrics_input_v: Path | None = None,
) -> dict[str, Any]:
    case = infer_case_name(workspace)
    workspace_input_path = infer_original_c(workspace, case)
    input_path = metrics_input_c if metrics_input_c is not None else workspace_input_path
    input_v_path = (
        metrics_input_v
        if metrics_input_v is not None
        else infer_original_v(workspace, case, workspace_input_path)
    )
    annotated_c_path = infer_annotated_c(workspace, case)
    function_name = infer_function_name(workspace, case)

    audit_ok, audit_detail = run_verify.verify_unified_cheating_audit_check(
        workspace_path=workspace,
        input_path=input_path,
        input_v_path=input_v_path,
        annotated_c_path=annotated_c_path,
    )
    details = [audit_detail]
    if not audit_ok:
        return {
            "pass": False,
            "case": case,
            "function_name": function_name,
            "detail": ";".join(details),
        }

    proof_ok, proof_detail = proof_artifact_check(
        workspace_path=workspace,
        function_name=function_name,
        input_path=input_path,
        input_v_path=input_v_path,
        annotated_c_path=annotated_c_path,
        timeout_seconds=timeout_seconds,
    )
    details.append(proof_detail)

    return {
        "pass": bool(proof_ok),
        "case": case,
        "function_name": function_name,
        "detail": ";".join(details),
    }


def discover_workspaces(paths: Iterable[Path]) -> list[Path]:
    workspaces: list[Path] = []
    for path in paths:
        if path.is_dir() and WORKSPACE_RE.match(path.name):
            workspaces.append(path)
        elif path.is_dir():
            workspaces.extend(check_verify_audit.discover_workspaces([path]))
    return sorted({path.resolve() for path in workspaces})


def check_one(source: Path, *, in_place: bool, keep_temp: bool, timeout_seconds: int) -> dict[str, Any]:
    source = source.resolve()
    if not source.is_dir():
        return {
            "workspace": str(source),
            "pass": False,
            "error": f"not a directory: {source}",
        }

    temp_dir: tempfile.TemporaryDirectory[str] | None = None
    temp_root: Path | None = None
    check_workspace = source
    try:
        metrics_input_c, metrics_input_v = metrics_input_paths(source)
        if not in_place:
            if keep_temp:
                temp_root = Path(tempfile.mkdtemp(prefix="cav_verify_pass_"))
            else:
                temp_dir = tempfile.TemporaryDirectory(prefix="cav_verify_pass_")
                temp_root = Path(temp_dir.name)
            check_workspace = copy_artifact_subset(source, temp_root)

        result = deterministic_check(
            check_workspace,
            timeout_seconds=timeout_seconds,
            metrics_input_c=metrics_input_c,
            metrics_input_v=metrics_input_v,
        )
        result["workspace"] = str(source)
        result["checked_workspace"] = str(check_workspace) if in_place or keep_temp else "<temporary>"
        result["in_place"] = in_place
        if not in_place and not keep_temp:
            result["detail"] = str(result["detail"]).replace(str(check_workspace), "<temporary>")
        return result
    except WorkspaceError as exc:
        return {
            "workspace": str(source),
            "checked_workspace": str(check_workspace) if in_place or keep_temp else "<temporary>",
            "pass": False,
            "error": str(exc),
        }
    finally:
        if temp_dir is not None:
            temp_dir.cleanup()


def print_text(results: list[dict[str, Any]]) -> None:
    for result in results:
        if result.get("error"):
            print(f"ERROR\t{result['workspace']}\t{result['error']}")
            continue
        status = "PASS" if result.get("pass") else "FAIL"
        print(
            f"{status}\t{result['workspace']}\t"
            f"case={result.get('case', '?')}\t"
            f"function={result.get('function_name', '?')}\t"
            f"{result.get('detail', '')}"
        )


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Deterministically judge generated verify workspaces without "
            "running an agent or trusting metrics.md."
        )
    )
    parser.add_argument("paths", nargs="+", type=Path, help="verify workspace path(s)")
    parser.add_argument(
        "--recursive",
        action="store_true",
        help="treat input directories as roots and discover verify_* workspaces below them",
    )
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    parser.add_argument(
        "--in-place",
        action="store_true",
        help="run directly in the input workspace and write audit logs there",
    )
    parser.add_argument(
        "--keep-temp",
        action="store_true",
        help="keep the temporary copied workspace for debugging",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=120,
        help="timeout in seconds for each symexec/coqc command (default: 120)",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    paths = discover_workspaces(args.paths) if args.recursive else [path.resolve() for path in args.paths]
    if not paths:
        print("ERROR\tno verify workspaces found", file=sys.stderr)
        return 2

    results = [
        check_one(
            path,
            in_place=args.in_place,
            keep_temp=args.keep_temp,
            timeout_seconds=args.timeout,
        )
        for path in paths
    ]

    if args.json:
        print(json.dumps({
            "ok": all(result.get("pass") for result in results),
            "results": results,
        }, indent=2, ensure_ascii=False))
    else:
        print_text(results)

    if any(result.get("error") for result in results):
        return 2
    return 0 if all(result.get("pass") for result in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
