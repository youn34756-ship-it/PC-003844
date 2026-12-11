# PC-3844 comparator reproduction

The registered task package uses Lean 4.35.0 and lists a 300-second limit. Use CPython 3.10.12 on Ubuntu 22.04 (including WSL). The exact frozen definitions were tested at task-package revision `915e1d190a1902739601a79d43a715ecf02ad283`. [Task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/915e1d190a1902739601a79d43a715ecf02ad283/tasks/PC-003844)

Set `repo` to the absolute path of this repository and `verifier` to the registered package's `tasks/PC-003844/tests/verifier` directory. With the registered dependencies installed:

```sh
trial=$(mktemp -d)
python3 "$repo/assemble_registered.py" "$verifier/lean/Challenge.lean" "$trial/submission"
cd "$verifier"
LEAN_CHECK_TIMEOUT=300 timeout 300s python3 -I check.py "$trial/submission"
```

The run with the exact registered definitions returned in 184.79 seconds. The comparator rejected both theorems at `PC003844.unitaryCompactSpace`. That instance uses the helper `unitary_entry_norm_le_one`, whose private name in the compiled proof depends on whether Lean reads the identical source as `Challenge.lean` or `Solution.lean`. [Original result](original_definition_check.txt) · [Printed proof terms](compactspace_pair_probe.txt)

For maintainers, a second run on a local copy tested whether making that one helper public fixes the rejection:

```sh
probe=$(mktemp -d)
cp -R "$verifier"/. "$probe"/
python3 "$repo/assemble_registered.py" "$probe/lean/Challenge.lean" "$probe/submission"
sed -i 's/^private theorem unitary_entry_norm_le_one /theorem unitary_entry_norm_le_one /' \
  "$probe/lean/Challenge.lean" "$probe/submission/Solution.lean"
cd "$probe"
LEAN_CHECK_TIMEOUT=300 timeout 300s python3 -I check.py "$probe/submission"
```

The local diagnostic accepted both theorems in 210.04 seconds and returned L4 with score 2. The original task package's recorded result remains `valid: false`. [Local diagnostic result](maintainer_probe.txt)
