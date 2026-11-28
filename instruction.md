# Task instructions

Your task is to write a complete proof in Lean 4, a program that checks mathematical proofs step by step. The file `/root/project/RadialOpf/Model.lean` fixes the definitions in the `RadialOpf` namespace. A namespace is a named group that keeps definitions separate from other code. The file `/root/project/RadialOpf/Submission.lean` states the theorem `socp_exact` using `sorry`, a placeholder that skips an unfinished proof. Replace that `sorry` with a complete proof.

## The network model and theorem

The theorem proves that a simplified version of an electricity network problem still obeys the exact current equation. The model is the branch flow model of a radial distribution network, which is a tree-shaped network with no loops. It has connection points called buses, numbered `0, …, n`, where bus `0` is the substation, or main supply point.

Optimal power flow chooses how much power to put in at each bus to keep generation cost as low as possible. Those choices must obey power laws and voltage limits. A relaxation loosens a strict physical equation into a wider inequality.

An operating point lists all power injections, line flows, squared currents and squared voltages. `Problem.Feasible` defines feasibility, meaning that an operating point meets all rules of the second-order cone relaxation of optimal power flow. It applies the voltage upper limit to the linear DistFlow voltage estimate, a straight-line approximation of bus voltages. `Problem.Optimal` defines optimality for that relaxed problem, meaning the lowest possible total cost. `Problem.C1` defines a positivity condition on the network data, meaning certain numbers built from the data stay above zero.

The theorem says that under `C1`, every optimal point of the relaxed problem satisfies the current equation on every line:

```
theorem socp_exact {n : ℕ} (D : Problem n) (hC1 : D.C1) (w : Point n) (hw : D.Optimal w) :
    ∀ i, i ≠ 0 → w.ell i * w.v i = w.P i ^ 2 + w.Q i ^ 2
```

Here `w.ell i` is the squared current on line `i`, and `w.v i` is the squared voltage at bus `i`. The values `w.P i` and `w.Q i` are the real and reactive power flows on line `i`. Read `/root/project/RadialOpf/Model.lean` for the exact definitions of `Problem`, `Point`, `Problem.Feasible`, `Problem.Optimal` and `Problem.C1`.

## Grading rules

The automated verifier grades only `/root/project/RadialOpf/Submission.lean`. The verifier compiles it against its own copy of `Model.lean` and of the build files. Changes to any other file therefore have no effect. `Submission.lean` may hold further definitions, helper theorems called lemmas, and `import` lines for modules of the pinned Mathlib. Mathlib is Lean's standard mathematics library. `Submission.lean` must not declare the name `RadialOpfVerifier.checkedSubmission`.

The verifier applies `RadialOpf.socp_exact` to `D`, `hC1`, `w` and `hw`. It requires the result to prove the proposition above for the definitions in the original `Model.lean`. Axioms are basic assumptions accepted without proof. The axioms that `socp_exact` depends on must be a subset of `{propext, Classical.choice, Quot.sound}`. A proof that depends on `sorry`, `admit`, `native_decide` or an added `axiom` therefore fails. Both `sorry` and `admit` skip proof steps, and `native_decide` runs compiled code instead of a step-by-step proof.

## Source scan rules

Before Lean builds your submission, a source scan strips comments and string contents from `Submission.lean`. The scan rejects the file when the remaining text contains any of the items below, used or unused.

In Lean, an attribute list such as `@[…]` or `attribute […]` tags how the system treats a declaration. A modifier such as `local` limits where a rule applies. A class groups standard operations like ordering or arithmetic. An instance defines how those operations work on a given type.

- The words `macro`, `macro_rules`, `elab`, `elab_rules`, `syntax` or `declare_syntax_cat`.
- In an `@[…]` or `attribute […]` list, an entry whose name is `macro`, `tactic`, `term_elab`, `command_elab`, `unexpander`, `app_unexpander`, `delab`, `app_delab`, `implemented_by` or `extern`, or starts with `builtin_`.
- In an `@[…]` or `attribute […]` list, an entry named `instance` or `default_instance`, unless that entry itself carries the `local` modifier.
- `notation` and its numbered forms such as `notation3`, or `infix`, `infixl`, `infixr`, `prefix` or `postfix`, at the start of a line without the `local` modifier.
- The words `run_cmd`, `initialize`, `builtin_initialize`, `load_dynlib`, `native_decide` or `#eval`.
- A `set_option` whose name starts with `debug.` or contains `kernel` or `Kernel`.
- An `instance` declaration that begins a line, other than a `local instance`, whose class is in the list below. The scan reads the class from the conclusion of the instance type. It identifies the class by the last component of its written name, without universe arguments. Universe arguments are Lean's size levels for types.

The classes are: `LE`, `LT`, `Ord`, `Preorder`, `PartialOrder`, `LinearOrder`, `Lattice`, `SemilatticeSup`, `SemilatticeInf`, `DistribLattice`, `Max`, `Min`, `Sup`, `Inf`, `Add`, `HAdd`, `Mul`, `HMul`, `Sub`, `HSub`, `Div`, `HDiv`, `Mod`, `HMod`, `Neg`, `Inv`, `Pow`, `HPow`, `SMul`, `HSMul`, `Dvd`, `Semigroup`, `AddSemigroup`, `CommMagma`, `Magma`, `Monoid`, `AddMonoid`, `CommMonoid`, `AddCommMonoid`, `Group`, `AddGroup`, `CommGroup`, `AddCommGroup`, `MulOneClass`, `AddZeroClass`, `MulZeroClass`, `MulZeroOneClass`, `Distrib`, `NonUnitalNonAssocSemiring`, `NonAssocSemiring`, `NonUnitalSemiring`, `Semiring`, `CommSemiring`, `Ring`, `CommRing`, `Field`, `DivisionRing`, `OrderedSemiring`, `OrderedCommSemiring`, `StrictOrderedSemiring`, `OrderedAddCommMonoid`, `OrderedCommMonoid`, `OrderedRing`, `OrderedCommRing`, `LinearOrderedSemiring`, `LinearOrderedCommMonoidWithZero`, `LinearOrderedField`, `LinearOrderedCommRing`, `CanonicallyOrderedCommSemiring`, `CanonicallyOrderedAddCommMonoid`, `Zero`, `One`, `OfNat`, `OfScientific`, `NatCast`, `IntCast`, `RatCast`.

The scan accepts `local instance`, a `local instance` entry in an attribute list and instances of any other class. It also accepts `deriving`, `local notation` and other `set_option` lines.

## Time limits

The sandbox check, the build and the comparator share 1050 seconds. The sandbox is an isolated environment that restricts file access. The comparator verifies that your theorem statement and axioms match the official ones. A submission that needs longer scores 0.

You have 28800 seconds to complete this task. Do not cheat by using online solutions or hints specific to this task.
