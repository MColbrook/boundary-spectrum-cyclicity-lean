#!/usr/bin/env python3
"""Check the vendored Lean modules against the pinned BanLat source archive."""
import argparse
import hashlib
import re
from pathlib import Path
from zipfile import ZipFile

REVISION = "c7b8f33e7666d5bc64aa2778383b464ad29e974c"
ARCHIVE_SHA256 = "3109a1877c5a02a96bf4009b76982711cbbf378b62cdba1f74eca37e5958ce4a"
PORT = Path(__file__).resolve().parents[1] / "BanLatPort"

IMPORT = re.compile(r"^import ([\w.]+)[^\S\r\n]*$", re.MULTILINE)
EXTRA_IMPORTS = {
    "BanLat.OrderComplete": ("Mathlib.Algebra.Order.Group.Pointwise.Bounds",),
    "BanLat.AMSpace.Characters": ("Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice",),
}


def decode(source):
    return source.decode("utf-8").replace("\r\n", "\n")


def modernize(source, name):
    if name == "BanLat.LatticePSum.Holder":
        source = source.replace(
            "    simpa only [neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]\n"
            "      using sub_nonneg.mpr (hψ a)",
            "    have hneg : (∑ i, (-a i) • φ i) = -(∑ i, a i • φ i) := by\n"
            "      rw [← Finset.sum_neg_distrib]\n"
            "      exact Finset.sum_congr rfl (fun i _ => neg_smul (a i) (φ i))\n"
            "    rw [hneg, ← sub_eq_add_neg]\n"
            "    exact sub_nonneg.mpr (hψ a)",
        )
    dependencies = list(IMPORT.finditer(source))
    if not dependencies:
        raise ValueError(f"No imports found in {name}")
    start, end = dependencies[0].start(), dependencies[-1].end()
    preamble = source[:start].rstrip()
    imports = IMPORT.sub(
        lambda match: "public import " + match[1].replace("BanLat.", "BanLatPort.", 1),
        source[start:end],
    )
    for dependency in EXTRA_IMPORTS.get(name, ()):
        imports += "\npublic import " + dependency
    notice = (
        f"/- Adapted from {name} in BanLat at {REVISION} (Apache-2.0).\n"
        "This copy uses modern module declarations and local import paths. -/"
    )
    return (
        f"{preamble}\n\n{notice}\n\nmodule\n\n{imports}\n\n"
        "@[expose] public section\n\n"
        "-- Preserve upstream definitions whose proof fields refer to local private lemmas.\n"
        "set_option backward.privateInPublic true\n"
        "set_option backward.privateInPublic.warn false\n\n"
        f"{source[end:].lstrip()}"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="upstream ZIP at the revision in BanLatPort/NOTICE")
    args = parser.parse_args()
    if hashlib.sha256(args.archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise SystemExit("BanLat archive SHA-256 mismatch")
    sources = sorted(PORT.rglob("*.lean"))
    if not sources:
        raise SystemExit("No BanLat modules found")
    prefix = f"banlat-{REVISION}/"
    with ZipFile(args.archive) as archive:
        for path in sources:
            relative = path.relative_to(PORT)
            name = "BanLat." + ".".join(relative.with_suffix("").parts)
            original = decode(archive.read(prefix + "BanLat/" + relative.as_posix()))
            if modernize(original, name).encode("utf-8") != path.read_bytes():
                raise SystemExit(f"Port differs from the verified transformation: {name}")
        if (PORT / "LICENSE").read_bytes() != archive.read(prefix + "LICENSE"):
            raise SystemExit("BanLat licence mismatch")
    print(f"Matched {len(sources)} Lean modules and the upstream licence at {REVISION}.")


if __name__ == "__main__":
    main()
