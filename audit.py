"""Ask Lean for the dependencies of each marked result after importing the library."""

from pathlib import Path
import re
import subprocess
import sys


def results():
    """Read the local #print directives, which use named namespaces."""
    for path in sorted(Path(".").glob("*.lean")):
        stack = []
        for line in path.read_text(encoding="utf-8").splitlines():
            fields = line.strip().split()
            if len(fields) == 2 and fields[0] == "namespace":
                stack.append(fields[1])
            elif stack and fields == ["end", stack[-1]]:
                stack.pop()
            elif fields[:2] == ["#print", "axioms"]:
                yield ".".join(stack + [fields[2]])


def main():
    targets = set(results())
    required = {
        "LeafTransfer.card_valid", "ThreeParents.rigid", "UnboundedTransfer.good_iff",
        "FixedTrees.every_size", "FixedTrees.unbounded", "FixedTrees.path_iff",
        "SmallMoves.sharp_two", "SmallMoves.sharp_three",
        "Normalized.normalized_reachable_two", "Normalized.normalized_reachable_three",
        "Dichotomy.uniform_iff", "Dichotomy.exact_iff",
        "Folded.exact_iff", "Folded.parent_exact_iff", "Folded.bounded_iff",
        "Folded.parent_path_iff", "Folded.bad5", "Folded.bad8", "Folded.bad9",
        "Folded.tree5", "Folded.tree8", "Folded.tree9", "Folded.Frame.graceful_iff",
        "MatchingBound.cycle_bad", "Menu.uniform_iff", "Menu.realize_linear",
        "Menu.high_tree_iff", "Menu.mixed_tree_iff", "Menu.four_tree_shift_exact",
        "Menu.ap_exact", "Menu.mixed_sixteen", "Menu.mixed_sixteen_reflected",
    }
    if required - targets:
        sys.exit(f"Missing audit targets: {sorted(required - targets)}")
    source = "import GracefulTransfers\n" + "".join(
        f"#print axioms {name}\n" for name in sorted(targets)
    )
    run = subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                         stdout=subprocess.PIPE, text=True)
    if run.returncode:
        sys.exit(run.stdout)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    checked = set()
    output = " ".join(run.stdout.split())
    for name, raw in re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output
    ):
        deps = {a.strip() for a in raw.split(",") if a.strip()}
        if deps - allowed:
            sys.exit(f"{name} has unexpected dependencies: {sorted(deps - allowed)}")
        checked.add(name)
    if checked != targets:
        sys.exit(f"Unmatched Lean reports: {sorted(checked ^ targets)}\n{run.stdout}")
    print(f"Axiom audit passed for {len(checked)} results. Allowed: {', '.join(sorted(allowed))}.")


if __name__ == "__main__":
    main()
