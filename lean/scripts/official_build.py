"""Genuine native-Lake build and freshness validation of every owned module.

Lake 5 has no jobs flag. Rehashed aggregate no-build probes identify the
stale frontier whose imports are current. Only those targets are built,
in batches of at most two in source-DAG order, before probing again. This avoids hundreds
of redundant invocations for current imports while retaining native Lake's
complete source/dependency freshness checks. No trace or cache file is ever
created or modified by this audit code.
"""
from pathlib import Path
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "audit"
OUT.mkdir(exist_ok=True)
sys.stdout.reconfigure(encoding="utf-8")


def now():
    return datetime.now(timezone.utc).isoformat()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_sources():
    return ([ROOT / "GoldbachChowla.lean", ROOT / "ErdosStraus.lean"] +
            sorted((ROOT / "GoldbachChowla").rglob("*.lean")) +
            sorted((ROOT / "ErdosStraus").rglob("*.lean")))


def mathematical_snapshot():
    paths = lean_sources() + [ROOT / name for name in
        ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "scripts/official_build.py"]]
    return {p.relative_to(ROOT).as_posix(): sha(p) for p in paths}


def without_comments(code):
    result, index, depth, string = [], 0, 0, False
    while index < len(code):
        pair = code[index:index+2]
        if depth:
            if pair == "/-":
                depth += 1; index += 2
            elif pair == "-/":
                depth -= 1; index += 2
            else:
                result.append("\n" if code[index] == "\n" else " "); index += 1
        elif not string and pair == "/-":
            depth = 1; index += 2
        elif not string and pair == "--":
            end = code.find("\n", index)
            index = len(code) if end < 0 else end
        else:
            char = code[index]
            result.append(char)
            if char == '"' and (index == 0 or code[index-1] != "\\"):
                string = not string
            index += 1
    return "".join(result)


def imports(path):
    code = without_comments(path.read_text(encoding="utf-8-sig"))
    names = []
    for match in re.finditer(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", code, re.M):
        names.extend(token for token in match[1].split() if token != "all")
    return names


def executable(explicit, name):
    path = explicit or shutil.which(name)
    if not path:
        raise SystemExit(f"{name} is not on PATH; supply --{name}-bin.")
    return str(Path(path).resolve())


def lean_process_count():
    if os.name == "nt":
        import csv
        result = subprocess.run(["tasklist", "/FI", "IMAGENAME eq lean.exe", "/FO", "CSV", "/NH"],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                text=True, encoding="utf-8", errors="replace")
        return sum(row and row[0].lower() == "lean.exe" for row in csv.reader(result.stdout.splitlines()))
    if Path("/proc").exists():
        count = 0
        for path in Path("/proc").glob("[0-9]*/comm"):
            try:
                count += path.read_text().strip() == "lean"
            except OSError:
                pass
        return count
    return None


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean-bin", type=Path)
parser.add_argument("--lake-bin", type=Path)
parser.add_argument("--freshness-only", action="store_true")
args = parser.parse_args()
lean, lake = executable(args.lean_bin, "lean"), executable(args.lake_bin, "lake")
env = dict(os.environ)
env["PATH"] = str(Path(lean).parent) + os.pathsep + env.get("PATH", "")
version = subprocess.run([lean, "--version"], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
if version.returncode or "version 4.35.0," not in version.stdout:
    raise SystemExit("The locked project requires Lean 4.35.0: " + version.stdout)

module_paths = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): p for p in lean_sources()}
graph = {name: [dep for dep in imports(path) if dep in module_paths]
         for name, path in module_paths.items()}
order, visited, visiting = [], set(), set()


def visit(name):
    if name in visited:
        return
    if name in visiting:
        raise SystemExit("Local module import cycle at " + name)
    visiting.add(name)
    for dep in graph[name]:
        visit(dep)
    visiting.remove(name); visited.add(name); order.append(name)


visit("GoldbachChowla")
root_closure = set(visited)
visit("GoldbachChowla.Audit")
if visited != set(module_paths):
    raise SystemExit("Owned/vendor modules missing from complete root+Audit closure: " +
                     repr(sorted(set(module_paths) - visited)))
before = mathematical_snapshot()
mode = "freshness" if args.freshness_only else "build"
log_path, report_path = OUT / f"official_lake_{mode}.log", OUT / f"official_lake_{mode}.json"
report = {"status": "running", "started_utc": now(), "lean_version": version.stdout.strip(),
          "official_engine": "Unmodified native lake.exe CLI", "lake_bin": lake, "lean_bin": lean,
          "scheduler": "Repeated aggregate native rehashed freshness probes and stale-frontier batches of at most two targets in source-DAG order",
          "maximum_frontier_batch_size": 2,
          "compiler_threads": 1, "maximum_lean_processes_permitted": 2,
          "mathematical_source_sha256_before": before,
          "owned_module_source_count": sum(n.startswith("GoldbachChowla") for n in module_paths),
          "vendor_module_source_count": sum(n.startswith("ErdosStraus") for n in module_paths),
          "root_local_module_closure": sorted(root_closure), "module_build_order": order,
          "source_import_graph": graph, "completed_targets": [], "validated_targets": [],
          "preflight_rounds": [], "commands": [],
          "traces_modified_by_audit_code": False, "complete_paper_formalization": False}
maximum, samples, violation = 0, 0, False


def save():
    report_path.write_text(json.dumps(report, indent=2), encoding="utf-8")


def run(command, log):
    global maximum, samples, violation
    record = {"command": command, "started_utc": now()}
    report["commands"].append(record); save()
    log.write("\nCOMMAND " + json.dumps(command) + "\n"); log.flush()
    proc = subprocess.Popen(command, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
    while proc.poll() is None:
        count = lean_process_count()
        if count is not None:
            samples += 1; maximum = max(maximum, count)
            if count > 2:
                violation = True
                if os.name == "nt":
                    subprocess.run(["taskkill", "/PID", str(proc.pid), "/T", "/F"],
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                else:
                    proc.terminate()
                break
        time.sleep(1)
    code = proc.wait()
    record.update(exit_code=code, finished_utc=now()); save()
    return code


save()
print(json.dumps({"started": mode, "targets": len(order), "log": str(log_path)}), flush=True)
exit_code = 1
try:
    preflight_command = [lake, "--no-ansi", "--no-build", "--rehash", "--no-cache", "build",
                         "GoldbachChowla", "+GoldbachChowla.Audit"]
    with log_path.open("w", encoding="utf-8") as log:
        log.write(version.stdout); log.flush()
        for round_index in range(1, len(order) + 2):
            preflight_path = OUT / f"official_lake_preflight_round_{round_index:03d}.log"
            with preflight_path.open("w", encoding="utf-8") as preflight_log:
                preflight_code = run(preflight_command, preflight_log)
            preflight_text = preflight_path.read_text(encoding="utf-8")
            stale = set(re.findall(r"^✖.*?Building\s+(\S+)", preflight_text, re.M))
            external_stale = sorted(stale - set(module_paths))
            frontier = [name for name in order if name in stale]
            report["preflight_rounds"].append({"round": round_index, "exit_code": preflight_code,
                "log": preflight_path.relative_to(ROOT).as_posix(), "log_sha256": sha(preflight_path),
                "stale_owned_frontier": frontier, "external_rebuild_targets": external_stale})
            report.update(native_preflight_exit_code=preflight_code,
                          native_preflight_log=preflight_path.relative_to(ROOT).as_posix(),
                          native_preflight_log_sha256=sha(preflight_path),
                          external_rebuild_targets=external_stale)
            save()
            if preflight_code == 0:
                report["validated_targets"] = order.copy(); save()
                break
            if args.freshness_only:
                raise RuntimeError("Native Lake reports stale source artifacts; run the source build.")
            if external_stale:
                raise RuntimeError("External cache dependencies need a separately ordered rebuild: " + repr(external_stale))
            if not frontier:
                raise RuntimeError("Native freshness probe failed without identifying an owned stale frontier; inspect its log.")
            repeated = set(frontier) & set(report["completed_targets"])
            if repeated:
                raise RuntimeError("Already-built targets remain stale: " + repr(sorted(repeated)))
            print(f"Round {round_index}: {len(frontier)} stale frontier targets; {len(order)} modules covered by aggregate probe", flush=True)
            for index in range(0, len(frontier), 2):
                batch = frontier[index:index + 2]
                code = run([lake, "--no-ansi", "--no-cache", "--fail-fast", "build"] +
                           ["+" + name for name in batch], log)
                if code:
                    raise RuntimeError(f"Native Lake target batch {batch} failed with exit {code}")
                report["completed_targets"].extend(batch); save()
                print(f"{len(report['completed_targets'])} stale targets built: {', '.join(batch)}", flush=True)
        else:
            raise RuntimeError("Freshness frontier did not converge within the module count.")
        if not args.freshness_only:
            code = run([lake, "--no-ansi", "--no-cache", "--fail-fast", "build",
                        "GoldbachChowla", "+GoldbachChowla.Audit"], log)
            if code:
                raise RuntimeError(f"Complete aggregate native Lake build failed with exit {code}")
        exit_code = run([lake, "--no-ansi", "--no-build", "--rehash", "--no-cache", "build",
                         "GoldbachChowla", "+GoldbachChowla.Audit"], log)
except Exception as error:
    report["failure_reason"] = str(error)
    print(str(error), flush=True)
after = mathematical_snapshot()
passed = exit_code == 0 and before == after and not violation
report.update(status="passed" if passed else "failed", finished_utc=now(), exit_code=exit_code,
              maximum_observed_lean_processes=maximum, process_monitor_samples=samples,
              process_limit_violated=violation, mathematical_source_unchanged=before == after,
              already_current_targets=[name for name in order if name not in report["completed_targets"]],
              mathematical_source_sha256_after=after,
              log=log_path.relative_to(ROOT).as_posix(),
              log_sha256=sha(log_path) if log_path.is_file() else None,
              source_compilation_verified=passed and not args.freshness_only,
              freshness_verified=passed)
save()
print(json.dumps({key: report[key] for key in ["status", "exit_code",
      "maximum_observed_lean_processes", "mathematical_source_unchanged", "log"]}), flush=True)
raise SystemExit(0 if passed else (exit_code or 1))
