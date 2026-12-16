#!/usr/bin/env python3
"""Reproduce the three Lean comparisons and the named axiom checks."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
REPORTS_FOR = {
    "comparator.json": ("Axioms.lean", "FullAxioms.lean"),
    "comparator.example.json": ("ExampleAxioms.lean",),
    "comparator.asymptotic.json": ("AsymptoticAxioms.lean",),
}
CONFIGS = tuple(REPORTS_FOR)
QUERIES = ("Axioms.lean", "FullAxioms.lean", "ExampleAxioms.lean", "AdditionalAxioms.lean",
           "AsymptoticAxioms.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COMPILER = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
CON_RON_SHA256 = "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"

# Built-ins selected by the Lean 4.35.0 release Comparator for standalone kernels.
QUOTIENT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
    "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat "
    "List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
).split()
AXIOM_REPORT = re.compile(
    r"'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)


def read_json(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def sha256(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(block)
    return result.hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def source_paths():
    paths = set()
    for location, directories, filenames in os.walk(ROOT):
        directories[:] = [d for d in directories if d not in {".git", ".lake", "__pycache__"}]
        for filename in filenames:
            if filename.endswith(".lean"):
                path = Path(location) / filename
                paths.add(path.relative_to(ROOT).as_posix())
    return paths


def audit(record):
    hashes = record["source_sha256"]
    require(set(record["permitted_axioms"]) == ALLOWED, "Unexpected axiom policy in the receipt.")
    require(source_paths() == set(hashes), "The set of Lean source files differs from the verification record.")
    require(set(record["config_sha256"]) == set(CONFIGS), "Unexpected Comparator configurations.")
    require(set(record["environment_sha256"]) == {"lean-toolchain", "lake-manifest.json"},
            "The toolchain or dependency receipt is missing.")
    for group in (hashes, record["config_sha256"], record["environment_sha256"]):
        for name, expected in group.items():
            path = ROOT / name
            require(path.is_file() and not path.is_symlink() and sha256(path) == expected,
                    f"File differs from the verified input: {name}")

    reports = record["axiom_reports"]
    require(set(reports) == set(QUERIES), "Unexpected axiom query files.")
    for query in QUERIES:
        source = (ROOT / query).read_text(encoding="utf-8")
        requested = re.findall(r"^#print axioms ([\w.]+)$", source, re.MULTILINE)
        require(len(requested) == len(reports[query]) and set(requested) == set(reports[query]),
                f"The declarations in {query} differ from the axiom receipt.")
        for declaration, axioms in reports[query].items():
            require(set(axioms) <= ALLOWED, f"Unpermitted axiom in the receipt for {declaration}.")

    for name in CONFIGS:
        config = read_json(name)
        require(set(config["permitted_axioms"]) == ALLOWED and not config["definition_names"]
                and config["enable_nanoda"], f"Unexpected trust settings: {name}")
        targets = config["theorem_names"]
        result = record["comparisons"][name]
        require(len(set(targets)) == len(targets) == result["theorems"],
                f"Unexpected theorem count: {name}")
        require(result["comparator_exit"] == result["con_ron_exit"] == 0, f"Failed kernel receipt: {name}")
        for verdict in ("nanoda kernel accepts the solution", "Lean default kernel accepts the solution",
                        "Your solution is okay!", f"con-ron: accepted {result['kernel_declarations']} declarations (--verified)"):
            require(verdict in result["output"], f"Missing kernel acceptance in the receipt: {name}")
        checked = {decl for query in REPORTS_FOR[name] for decl in reports[query]}
        require(set(targets) <= checked, f"A compared theorem has no axiom report: {name}")
    print(f"Matched {len(hashes)} Lean sources, {len(CONFIGS)} configurations and the toolchain and dependency pins.")
    print("Recorded axiom reports:", ", ".join(f"{p} ({len(reports[p])})" for p in QUERIES))


def run(command, *, capture=False, stdout=None):
    print("$ " + shlex.join(str(a) for a in command), flush=True)
    if capture:
        result = subprocess.run(command, cwd=ROOT, text=True, encoding="utf-8", errors="replace",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout
    subprocess.run(command, cwd=ROOT, stdout=stdout, check=True)


def live_axioms(record):
    for query in QUERIES:
        output = run(["lake", "env", "lean", query], capture=True)
        reports = {name: set(filter(None, (item.strip() for item in axioms.split(","))))
                   for name, axioms in AXIOM_REPORT.findall(output)}
        expected = {name: set(axioms) for name, axioms in record["axiom_reports"][query].items()}
        require(reports == expected, f"Live axiom report differs: {query}")


def compare_exports(config_name, checker, record, directory):
    config = read_json(config_name)
    targets = QUOTIENT + config["theorem_names"] + config["permitted_axioms"] + PRIMITIVES
    exports = {}
    for key in ("challenge", "solution"):
        module = config[key + "_module"]
        path = directory / (module + ".ndjson")
        with path.open("wb") as stream:
            run(["lake", "env", "leanexport", module, "--", *targets], stdout=stream)
        with path.open("rb") as stream:
            header = json.loads(stream.readline())["meta"]
        require(header["lean"]["githash"] == COMPILER, f"Unexpected compiler in {module} export.")
        digest = sha256(path)
        recorded = record["comparisons"][config_name][key + "_sha256"]
        print(f"{module} export SHA-256 {digest}", flush=True)
        require(digest == recorded, f"The {module} export differs from the recorded verification input.")
        exports[key] = path
    run(["lake", "comparator", "--config", config_name, "--challenge-from-export", exports["challenge"],
         "--solution-from-export", exports["solution"]])
    output = run([str(checker), "--jobs=2", "--verified", exports["solution"]], capture=True)
    match = re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)(?: t=[0-9.]+s)?$", output, re.M)
    require(match is not None, "Missing verified acceptance from con-ron.")
    require(int(match[1]) == record["comparisons"][config_name]["kernel_declarations"],
            f"The con-ron declaration count differs from the receipt: {config_name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--audit", action="store_true", help="check the recorded inputs and results offline")
    mode.add_argument("--checkers", type=Path, metavar="BIN_DIR",
                      help="also reproduce the recorded exports and verify them with the pinned Linux con-ron binary")
    args = parser.parse_args()
    record = read_json("verification.json")
    audit(record)
    if args.audit:
        return
    checker = None
    if args.checkers:
        checker = (args.checkers / "con-ron").resolve(strict=True)
        require(sha256(checker) == CON_RON_SHA256, "The con-ron binary has an unexpected SHA-256.")
    version = run(["lake", "env", "lean", "--version"], capture=True)
    require("version 4.35.0," in version and COMPILER in version, "Expected the pinned Lean compiler.")
    run(["lake", "build", "Challenge", "Solution", "ExampleChallenge", "ExampleSolution",
         "AsymptoticChallenge", "AsymptoticSolution",
         *(Path(query).stem for query in QUERIES)])
    live_axioms(record)
    for config in CONFIGS:
        run(["lake", "comparator", "--config", config])
        if checker:
            with tempfile.TemporaryDirectory(prefix="cyclicity-exports-") as directory:
                compare_exports(config, checker, record, Path(directory))
    print("All comparisons and all live axiom queries passed.")


if __name__ == "__main__":
    main()
