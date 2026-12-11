# PC-3844 · Relative unitary two-designs on the open brickwork chain

The Lean development proves that anticoncentration implies a relative unitary two-design with a power-law error bound. It also proves a depth bound of order `log(n / δ)` for every even chain length and every local dimension at least two. Both statements are from [Physics Commons problem PC-3844](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3844).

The proof reduces the two-copy channel to a Markov kernel on swap signs. The signs are the edge variables of a one-dimensional Ising bridge. Controlling changes of the log likelihood under one spin flip proves relative mixing. A collision lower bound yields the converse estimate on the mixing scale.

## Verification

- [Lean proof](submission/Solution.lean) · [Axiom audit](lean_audit.txt) · [Mathematical proof](Proof.md)
- [Official passing rerun](https://github.com/OpenRSI-Foundation/physics-commons/issues/495#issuecomment-7612102963) · [Original comparator output](check_output.txt) · [Original definitions and checker diagnostic](Checker.md)
- [Work log](log.md) · [Redacted Codex trajectory excerpt](trace/codex-pc3844.jsonl) · [Exact finite sanity check](finite_check.py)

Physics Commons fixed the private-helper comparison and reran the proof from commit `21a3b0d4842d` with the registered definitions inserted. Both theorems passed in 325 seconds with grade A, milestone L4, and score 2. [Maintainer's fix](https://github.com/OpenRSI-Foundation/physics-commons/issues/495#issuecomment-7611674951) · [Passing verdict](https://github.com/OpenRSI-Foundation/physics-commons/issues/495#issuecomment-7612102963)

The third check ran directly against commit `00295f4ae74b` and rejected both targets at the `PC003844.unitaryCompactSpace` comparison. The two commits contain byte-identical `submission/Solution.lean` files. The passing rerun used the registered setup and public helpers described in the maintainer's note. The latest automated status is checker-failed and the issue remains under review. [Commit diff](https://github.com/youn34756-ship-it/PC-003844/compare/21a3b0d4842d...00295f4ae74b) · [Latest automated verdict](https://github.com/OpenRSI-Foundation/physics-commons/issues/495#issuecomment-7626222314)

The standalone file compiled in 86.90 seconds during a concurrent verifier run. Both theorems use only `propext`, `Classical.choice`, and `Quot.sound`. Its SHA-256 is `57f0bfb61785d32195ec4241e0e85fe09ab3dc74428d6f2860278ee511d8b27d`.

The task package lists a 300-second limit. The official passing rerun took 325 seconds in that run. For the original reproduction or the local diagnostic with the registered setup, use CPython 3.10.12 and Lean 4.35.0 under Ubuntu 22.04. See [the commands and results for each configuration](Checker.md). To reproduce the direct check from `tasks/PC-003844/tests/verifier`, run:

```sh
LEAN_CHECK_TIMEOUT=300 timeout 300s python3 -I check.py /absolute/path/to/PC-003844/submission
```

From the installed Lean project with the registered dependencies, compile the development and print the axiom audit:

```sh
lake env lean /absolute/path/to/PC-003844/submission/Solution.lean
```

The submitted Lean file contains the proof and its setup. The helper below pairs the same proof with the original registered definitions from a separately downloaded copy of the task package. It writes a checker candidate to the chosen output directory:

```sh
python3 assemble_registered.py /path/to/tasks/PC-003844/tests/verifier/lean/Challenge.lean /tmp/pc3844-submission
```

## Sources

- Physics Commons (OpenRSI-Physics), problem PC-3844 and the original Lean registration. [Problem page](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3844) · [Task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks)
- Daniel Belkin, James Allen and Bryan K. Clark, *Apparent Universal Behavior in 2nd Moments of Random Quantum Circuits*. [arXiv:2510.23726](https://arxiv.org/abs/2510.23726)
- Markus Heinrich, Jonas Haferkamp, Ingo Roth and Jonas Helsen, *Anticoncentration Is (Almost) All You Need*. [arXiv:2510.23719](https://arxiv.org/abs/2510.23719)
- Zixuan He, *Logarithmic-depth relative two-designs in ordinary brickwork circuits*, v1.0 (30 November 2026), for the open-chain qubit depth theorem and its proof. [DOI 10.5281/zenodo.24670314](https://doi.org/10.5281/zenodo.24670314)

OpenAI Codex assisted with mathematical research, Lean formalization, and reproducibility checks. The author is Jing-Hong Han, College of Science, China Agricultural University.
