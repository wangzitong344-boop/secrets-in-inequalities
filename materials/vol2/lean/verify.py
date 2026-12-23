"""Audit expected #print axioms output in a trusted Lean project. Python 3.10+."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ALLOW = {"propext", "Classical.choice", "Quot.sound"}
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
LIST = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)

def inspect_log(log, names, code):
    results = {name: [] for name in names}
    for name in EMPTY.findall(log):
        if name in results:
            results[name].append([])
    for name, raw in LIST.findall(log):
        if name in results:
            results[name].append(sorted(s.strip() for s in raw.split(",") if s.strip()))
    rows = []
    for name, hits in results.items():
        found = hits[0] if len(hits) == 1 else None
        status = ("build_failed" if code != 0 else
                  "missing_or_duplicate_report" if found is None else
                  "unexpected_axiom" if set(found) - ALLOW else "passed")
        rows.append({"declaration": name, "status": status, "axioms": found})
    return rows

def main():
    p = argparse.ArgumentParser(description="Run from the project root. Read only trusted sources.")
    p.add_argument("manifest", type=Path, help="UTF-8 JSON mapping Lean files to fully qualified names")
    p.add_argument("--direct", action="store_true", help="Use lean on PATH inside an existing environment")
    p.add_argument("--output", type=Path, help="Write results and raw logs as UTF-8 JSON")
    p.add_argument("--jobs", type=int, default=2, help="Lean threads per file")
    args = p.parse_args()
    cmd = ["lean"] if args.direct else ["lake","env","lean"]
    manifest = json.loads(args.manifest.read_text(encoding="utf-8-sig"))
    if not isinstance(manifest, dict) or not manifest:
        p.error("Supply at least one file and one expected name.")
    seen = set()
    for key,names in manifest.items():
        path = Path(key)
        if not path.is_file() or path.suffix != ".lean" or not path.resolve().is_relative_to(Path.cwd().resolve()):
            p.error(f"Expected a local .lean file under the project root: {key}")
        if not isinstance(names,list) or not names or any(not isinstance(n,str) or not n.strip() for n in names):
            p.error(f"Missing declaration names for {key}")
        if len(set(names)) != len(names) or seen.intersection(names):
            p.error(f"Duplicate name in {key}")
        seen.update(names)
    if args.output and (args.output.resolve() in {Path(k).resolve() for k in manifest} | {args.manifest.resolve()}
                        or args.output.suffix.lower() != ".json"):
        p.error("Use a separate result JSON file.")
    version = subprocess.check_output(cmd+["--version"],encoding="utf-8").strip()
    print(version,flush=True)
    report = {"lean":version, "files":{}}
    passed = 0
    for key,names in manifest.items():
        path = Path(key)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        r = subprocess.run(cmd+[f"-j{args.jobs}", str(path.resolve())], stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf-8",errors="replace")
        raw = r.stdout
        rows = inspect_log(raw, names, r.returncode)
        if digest != hashlib.sha256(path.read_bytes()).hexdigest():
            for row in rows:
                row["status"] = "file_changed"
        report["files"][key] = {"sha256":digest,"exit_code":r.returncode,"checks":rows,"log":raw}
        good = sum(row["status"] == "passed" for row in rows)
        passed += good
        print(f"{key}: {good}/{len(names)}",flush=True)
        if good != len(names) or "warning:" in raw:
            print(raw,flush=True)
        if args.output:
            args.output.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(f"Total {passed}/{len(seen)} declarations")
    return int(passed != len(seen))

if __name__ == "__main__":
    sys.exit(main())
