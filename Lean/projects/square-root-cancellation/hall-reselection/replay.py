"""Rebuild the finite Hall certificates from the published C++ sources."""

import argparse
import os
import subprocess
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
TOOLS = HERE.parents[3] / "tools/fvlt-fourier"
PRIOR = HERE.parent / "hall-cluster-census"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("window_slots", "moving", "slot_peak"))
    mode = parser.parse_args().mode
    with TemporaryDirectory(prefix="fvlt-hall-reselection-") as scratch:
        build = Path(scratch)
        src = f"{mode}.cpp"
        for source in (HERE / src, TOOLS / "rank_transport_policy3_base.cpp"):
            copyfile(source, build / source.name)
        if mode == "moving":
            census = (PRIOR / "census.cpp").read_bytes()
            marker = b"int main(int argc, char** argv) {"
            if census.count(marker) != 1:
                raise ValueError("Could not isolate the pinned census implementation")
            (build / "census_reused.hpp").write_bytes(census.split(marker)[0])
            point = TOOLS / "rank_transport_policy3_point.cpp"
            code = point.read_bytes()
            entry = b"int main(int argc,char** argv) {"
            if code.count(entry) != 1:
                raise ValueError("Could not isolate the pinned point solver")
            (build / point.name).write_bytes(
                code.replace(entry, b"int policy3_point_main(int argc,char** argv) {")
            )
            copyfile(HERE / "OLD-CUTS.tsv", build / "OLD-CUTS.tsv")
        executable = build / "replay"
        subprocess.run(
            [os.environ.get("CXX", "g++"), "-O3", "-std=c++20", src, "-o", str(executable)],
            cwd=build, check=True,
        )
        subprocess.run([str(executable)], cwd=build, check=True)


if __name__ == "__main__":
    main()
