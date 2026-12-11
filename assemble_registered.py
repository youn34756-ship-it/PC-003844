"""Combine the original proof with a locally obtained PC-3844 registration."""

import argparse
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("challenge", type=Path)
    parser.add_argument("output_directory", type=Path)
    args = parser.parse_args()

    solution = Path(__file__).parent / "submission" / "Solution.lean"
    registered = args.challenge.read_text(encoding="utf-8")
    _, separator, proof = solution.read_text(encoding="utf-8").partition(
        "/- PC-3844 proof development -/"
    )
    registered_setup, first_target, targets = registered.partition(
        "\ntheorem anticoncentration_implies_relative_two_design :"
    )
    if not separator or not first_target or "theorem logarithmic_depth_relative_two_design :" not in targets:
        parser.error("expected the PC-3844 registration and the submission proof marker")

    args.output_directory.mkdir(parents=True, exist_ok=True)
    output = args.output_directory / "Solution.lean"
    with output.open("x", encoding="utf-8", newline="\n") as file:
        file.write(registered_setup.rstrip() + "\n\nend\nend PC003844\n" + proof)
    print(output)


if __name__ == "__main__":
    main()
