# radial-opf-exactness

## Overview

This project is a formal proof task built in Lean 4, a computer program that checks mathematical proofs step by step. It follows the layout of the [Terminal-Bench-Science](https://github.com/harbor-framework/terminal-bench-science) Lean tasks. The solver must write a complete proof using Lean 4 and Mathlib, Lean's standard mathematics library. The proof may rely on the three standard axioms only. Axioms are basic assumptions that a proof accepts without proving them.

Electricity network operators choose how much power to put into each connection point, called a bus. They aim to keep generation cost as low as possible while obeying power flow laws and voltage limits. One physical law makes this problem nonconvex, meaning a choice that looks best nearby may not be the best overall. Replacing that strict law with a looser inequality creates a convex problem, called a relaxation. This task formalises a 2015 theorem by Gan, Li, Topcu and Low. The theorem applies to a tree network, meaning a network shaped like a tree with no loops. When a positivity condition called C1 holds, every lowest-cost solution of the relaxed problem still obeys the original physical law. That relaxed solution is therefore a best overall solution to the original problem.

The repository holds the task instructions in [instruction.md](instruction.md) and the environment and verifier settings in [task.toml](task.toml). It includes the Lean 4 network model, a starting file for the solver, a complete reference proof and a worked example network. It also provides the automated verifier, sandbox scripts and a local checking script.

| | |
|---|---|
| **Author** | Victor Onwuanaku (Independent), [github.com/victoronwuanaku](https://github.com/victoronwuanaku) |
| **Domain** | engineering-sciences / electrical-engineering / power-systems |
| **Tags** | `lean4` `mathlib` `formal-proof` `theorem-proving` `optimal-power-flow` `convex-relaxation` `power-systems` |
| **Toolchain** | Lean 4.35.0, Mathlib v4.35.0, commit `56a0058` |
| **Expert time estimate** | 24 hours |
| **Agent budget** | 8 hours |
| **Resources** | 4 CPUs, 8 GB RAM |

## The result

The theorem proves that a convex relaxation of optimal power flow is exact on a tree network under condition C1. Optimal power flow chooses the power injected, or put in, at each bus to minimise generation cost. Those choices must obey power flow laws and voltage limits. Each line carries two parts of electrical power, called real power `P` and reactive power `Q`. One law links the squared current `ell` on a line to `P`, `Q` and the squared voltage `v` at its end:

```
ell * v = P^2 + Q^2
```

This equation makes the problem nonconvex. In a convex problem, the set of allowed choices has no dents or gaps. The straight segment between any two allowed choices stays allowed. The second-order cone relaxation replaces the equation with `ell * v >= P^2 + Q^2`, a convex cone constraint. The relaxation is exact when every solution of the relaxed problem still satisfies the original equation. When exactness holds, the relaxed solution is a global optimum, meaning the best possible solution to the original problem overall.

This result is Theorem 2 of L. Gan, N. Li, U. Topcu and S. H. Low, "Exact Convex Relaxation of Optimal Power Flow in Radial Networks", IEEE Transactions on Automatic Control 60(1), 2015. The paper is available at [arXiv:1311.7170](https://arxiv.org/abs/1311.7170). A radial network is a tree network with no loops. The theorem states that the relaxation is exact on a tree network when two conditions hold. First, the voltage upper limit applies to the linear DistFlow voltage estimate, a straight-line approximation of bus voltages. Second, condition C1 holds for the line impedances and the upper bounds on power injections. Line impedance is the electrical resistance and reactance of a line, which oppose power flow and cause voltage drops.

```lean
theorem socp_exact {n : ℕ} (D : Problem n) (hC1 : D.C1) (w : Point n) (hw : D.Optimal w) :
    ∀ i, i ≠ 0 → w.ell i * w.v i = w.P i ^ 2 + w.Q i ^ 2
```

A search on 2026-11-27 found no other machine-checked proof of this theorem in Lean, Coq or Isabelle. Lean, Coq and Isabelle are three computer proof checkers.

## Difficulty

The hard part of this task is turning a published research proof into Lean code that works for any tree network. The theorem is well known in power systems optimisation, and its proof idea is published. The solver must formalise that proof, meaning write every logical step in Lean on a general tree.

The frozen model in [Model.lean](environment/project/RadialOpf/Model.lean) cannot change. It labels the buses `0, …, n`, where bus `0` is the substation, or main supply point. Each other bus `i` connects to an earlier parent bus with `parent i < i`. That numbering lets every proof by induction walk through the tree step by step. Induction proves a base case and then shows each later step follows from earlier ones. The model defines feasibility, optimality and C1 with pairs of real numbers and finite sums. Feasibility means an operating point satisfies every rule and limit of the relaxed problem.

The proof has four parts that each need care:

- **Flow bounds.** The flow on a line is at most the sum of the power injections it supplies. Proving this requires summing across a subtree, which is a bus together with all buses connected beyond it.
- **A second operating point.** Start from a solution that breaks the current equation on some line. The proof builds a feasible operating point with a lower cost. This construction changes the flows and currents along the path to the substation and changes the voltages everywhere.
- **Positivity.** The flow changes stay positive along the path. Condition C1 enters here through products of 2x2 matrices, which are two-by-two grids of numbers that are not themselves positive.
- **Feasibility.** The new operating point must satisfy all ten constraints of the relaxed problem.

## Reference solution

[solution/Submission.lean](solution/Submission.lean) holds a complete reference proof of 836 lines. Running `#print axioms` on `RadialOpf.socp_exact` reports `propext`, `Classical.choice` and `Quot.sound` only. The proof uses no `sorry`, which is a placeholder that skips a proof step. It also uses no `native_decide`, which runs compiled code instead of building a proof, and no added axiom.

The reference proof follows the paper's route, with one change in the positivity step:

1. Pick the line with the smallest index `m` that breaks the current equation. Every line between line `m` and the substation then satisfies the equation.
2. Replace the squared current on line `m` with `(P^2 + Q^2) / v`. Walk up the path to the substation. At each bus, recompute the flow and then recompute the squared current from the current equation with the old voltage.
3. Add the resulting changes in voltage drops along each path to obtain the new voltages.
4. Prove that the flow changes stay positive at every step. The paper proves this with a telescoping identity for matrix products, where neighbouring terms cancel out. Instead, the Lean proof defines a set of vectors `Pos t`. These vectors stay positive under all products of the C1 matrices above bus `t`. Here a vector is a pair of numbers. This set stays closed under addition and positive scaling. One step of the recursion maps `Pos t` into `Pos (parent t)`. A plain induction along the path then replaces the telescoping sum.
5. Show that positive flow changes raise every voltage and lower the substation injection. The new operating point is feasible and strictly cheaper, which contradicts optimality.

[tests/NonVacuity.lean](tests/NonVacuity.lean) gives a two-bus network where C1 holds and the relaxed problem has a solution. This example shows that a network can meet all hypotheses of the theorem together.

## Verification

An automated verifier grades only `/root/project/RadialOpf/Submission.lean` inside a separate software container with no network access. A container is an isolated environment that runs the exact same Lean and Mathlib build. The grading tool is `lake comparator`, which comes with Lean 4.35.0. The verifier gives a reward of 1 when all three checks pass, and 0 otherwise.

1. **The submission exists.** The verifier confirms that `/root/project/RadialOpf/Submission.lean` is present.
2. **The file passes the source scan in the instructions.** A source scan strips comments and string contents from the file before Lean compiles it. It rejects syntax and elaborator extensions, which alter how Lean reads or interprets code. It rejects compile-time code execution, native and compiler-trust escapes, and options that alter Lean's kernel. Lean's kernel is the small core program that verifies proofs. The scan also rejects typeclass instances, which define standard operations for ordering, arithmetic or numerals. A file that fails the scan scores 0. The soundness of the proof check does not rest on the scan.
3. **`lake comparator --paranoid` accepts the proof.** The verifier copies the submitted file into a fresh copy of the trusted project. First, it builds and exports [Challenge.lean](tests/Challenge.lean), which imports only the frozen model and states the graded theorem. Next, it builds the submission and [CheckedSubmission.lean](tests/CheckedSubmission.lean), which states the same theorem and proves it by applying `RadialOpf.socp_exact`. The comparator requires that both statements and every definition they mention match exactly. It requires that the proof's axioms stay within `propext`, `Quot.sound` and `Classical.choice`. Lean's kernel and five independent external proof checkers must all accept the exported declarations.

The official statement lives in a module that never sees the submission, so a submission cannot change it. Shadowed names, instances or notation are new definitions that reuse an existing name to alter its meaning. They produce a compiled statement that differs from the exported one, and the comparator rejects that difference.

The verifier compiles the submission as an unprivileged user inside a sandbox, an isolated environment that blocks outside file access. It uses bubblewrap where Linux namespaces work and Landlock where they do not. [tests/SECURITY.md](tests/SECURITY.md) lists the version pins and the trust boundary.

## What has been run

The proof, source scan, local checker and comparator all passed their runs. The verifier image and both GitHub Actions workflows also passed. The agent image and the Harbor runs have not run yet.

In the table below, `sorryAx` is the axiom Lean records when a file uses `sorry`. Harbor is the framework that runs these tasks, and `harbor lint` checks the task folder against its default rules. An oracle run tests the reference proof through Harbor, and an empty-agent run tests an unsolved task. GitHub Actions workflows are automated scripts that run on GitHub when code is pushed.

| Check | State |
|---|---|
| Model, starting file, reference proof and worked example build under Lean 4.35.0 and Mathlib v4.35.0 | Run on macOS, 2026-11-28. Pass. |
| Axioms of the reference proof and of the worked example | Run. `propext`, `Classical.choice`, `Quot.sound`. |
| Source scan on the reference proof, on 34 copies with one banned construct each and on 13 copies with one accepted construct each | Run. The reference and the 13 accepted copies pass. Each of the 34 is rejected. |
| Statement and axiom check on the reference proof and the starting file | Run. The reference passes. The starting file fails on `sorryAx`. |
| `lake comparator` on the reference proof, sandbox off, Lean's kernel only | Run. Accepted in 154 seconds. |
| `lake comparator` on the starting file, sandbox off | Run. Rejected: `Illegal axiom detected: 'sorryAx'`. |
| `lake comparator` on a submission that weakens the statement under the same name, sandbox off | Run. Rejected: `CheckedSubmission` does not type-check. |
| `authoring/check_local.sh` on the reference proof and on the starting file | Run. Pass and fail, as intended. |
| `lake comparator --paranoid` on the reference proof, sandbox off | Run on macOS, 2026-11-28. Accepted in 216 seconds by Lean's kernel and the five external checkers. |
| `lake comparator` on a second proof by a different route, sandbox off | Run. Accepted. |
| `lake comparator` on a proof that uses an added axiom, sandbox off | Run. Rejected: `Illegal axiom detected`. |
| Verifier container, `tests/Dockerfile`, with the sandbox | Run on GitHub Actions, 2026-11-28. The image builds. In the Landlock sandbox under `--paranoid`, the reference proof scores 1 in 33 seconds and the starting file scores 0 on `sorryAx`. |
| Agent container, `environment/Dockerfile` | Not run. |
| Oracle and empty-agent runs through Harbor | Not run. |
| `harbor lint` on the task folder, default rules | Run. No finding. |
| GitHub Actions workflows | Run on the first push, 2026-11-28. Both pass. `lean.yml` builds the proofs and checks the axioms. `verifier.yml` builds the verifier image and grades the reference proof and the starting file in the sandbox. |

The container files come from a Terminal-Bench-Science task and have not been built for this task. The Mathlib cache checksum in both Dockerfiles comes from that same task, which pins the same Mathlib commit. A checksum is a short verification code that confirms a downloaded file matches the expected version.

## Layout

The repository separates the task files, the solver's Lean project, the reference proof, the verifier and the local checking script.

```
instruction.md            the task text
task.toml                 environment and verifier settings
environment/
  Dockerfile              the agent's image
  project/                the Lean project the agent works in
    RadialOpf/Model.lean        frozen definitions
    RadialOpf/Submission.lean   the theorem, with `sorry`
solution/
  Submission.lean         the reference proof
  solve.sh                installs it and builds
tests/
  Dockerfile              the verifier's image
  test.sh                 entry point, writes the reward
  test_verify.py          the three checks
  test_proof.py           runs `lake comparator` in the sandbox
  Challenge.lean          the graded statement
  CheckedSubmission.lean  the statement proved from the submission
  comparator.json         theorem name and permitted axioms
  NonVacuity.lean         a network that meets every hypothesis
  project/                the verifier's trusted copy of the Lean project
  sandbox.c, sandbox.sh, install-*.sh, SECURITY.md
authoring/
  check_local.sh          checks a submission without the containers
```

## Checking a submission locally

You can check the reference proof or another submission on your own computer without using containers. First install Lean through [elan](https://github.com/leanprover/elan), a version manager for Lean, and run these commands:

```bash
cd environment/project
lake exe cache get        # downloads the Mathlib build
lake build                # builds the task as the solver receives it
cd ../..
authoring/check_local.sh                          # checks the reference proof
authoring/check_local.sh path/to/Submission.lean  # checks another proof
```

`check_local.sh` runs in a temporary folder with no sandbox. Use the verifier container to grade code you do not trust.

The model imports eight Mathlib modules instead of the whole library. A file that imports all of Mathlib needs several GB of memory to load, and the proof needs none of the rest. A submission may add further imports.

## How this was built

The author built this project with AI assistance. An AI coding agent drafted the model and wrote the reference proof under the author's direction. The Lean compiler and kernel checked each proof.

## Credits and licence

This repository follows the Terminal-Bench-Science task layout and verifier, and uses the [Apache License 2.0](LICENSE). The files listed in [NOTICE](NOTICE) come from its `gen-turan-paths` task.
