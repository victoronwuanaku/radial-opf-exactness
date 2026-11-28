import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Branch flow model of a radial distribution network

Buses are `0, …, n`. Bus `0` is the substation. Every other bus `i` has a parent
bus `parent i`, and line `i` joins bus `i` to its parent. A quantity that belongs
to a line carries the index of the line's child bus. Entries at index `0` of line
quantities and of per-bus limits are unused.

All voltages and currents are squared magnitudes. Power injections are positive
for generation and negative for load. Line flows are measured at the child end
and are positive towards the substation.
-/

noncomputable section

namespace RadialOpf

/-- Data of the optimal power flow problem on a radial network with buses `0, …, n`. -/
structure Problem (n : ℕ) where
  /-- Parent bus of each bus. -/
  parent : Fin (n + 1) → Fin (n + 1)
  parent_zero : parent 0 = 0
  parent_lt : ∀ i, i ≠ 0 → parent i < i
  /-- Line resistance. -/
  r : Fin (n + 1) → ℝ
  /-- Line reactance. -/
  x : Fin (n + 1) → ℝ
  r_pos : ∀ i, i ≠ 0 → 0 < r i
  x_pos : ∀ i, i ≠ 0 → 0 < x i
  /-- Squared voltage magnitude at the substation. -/
  v0 : ℝ
  /-- Lower limit on squared voltage magnitude. -/
  vlo : Fin (n + 1) → ℝ
  /-- Upper limit on squared voltage magnitude. -/
  vhi : Fin (n + 1) → ℝ
  vlo_pos : ∀ i, i ≠ 0 → 0 < vlo i
  /-- Allowed (real, reactive) power injections at each bus. -/
  inj : Fin (n + 1) → Set (ℝ × ℝ)
  /-- Upper bound on real power injection. -/
  pbar : Fin (n + 1) → ℝ
  /-- Upper bound on reactive power injection. -/
  qbar : Fin (n + 1) → ℝ
  inj_le : ∀ i, i ≠ 0 → ∀ s ∈ inj i, s.1 ≤ pbar i ∧ s.2 ≤ qbar i
  /-- Generation cost at each bus as a function of its real power injection. -/
  cost : Fin (n + 1) → ℝ → ℝ
  cost_zero_strictMono : StrictMono (cost 0)

/-- An operating point: injections `p`, `q`, line flows `P`, `Q`, squared line
currents `ell` and squared bus voltages `v`. -/
structure Point (n : ℕ) where
  p : Fin (n + 1) → ℝ
  q : Fin (n + 1) → ℝ
  P : Fin (n + 1) → ℝ
  Q : Fin (n + 1) → ℝ
  ell : Fin (n + 1) → ℝ
  v : Fin (n + 1) → ℝ

variable {n : ℕ}

namespace Problem

/-- Real power delivered to bus `i` by the lines from its children. -/
def recvP (D : Problem n) (w : Point n) (i : Fin (n + 1)) : ℝ :=
  ∑ h : Fin (n + 1), if h ≠ 0 ∧ D.parent h = i then w.P h - D.r h * w.ell h else 0

/-- Reactive power delivered to bus `i` by the lines from its children. -/
def recvQ (D : Problem n) (w : Point n) (i : Fin (n + 1)) : ℝ :=
  ∑ h : Fin (n + 1), if h ≠ 0 ∧ D.parent h = i then w.Q h - D.x h * w.ell h else 0

/-- Bus `i` lies on the path from bus `h` to the substation, `h` itself included. -/
def OnPath (D : Problem n) (i h : Fin (n + 1)) : Prop :=
  ∃ k : ℕ, D.parent^[k] h = i

open Classical in
/-- Sum of the injections `p` at the buses supplied through line `i`. With `p`
the real (reactive) injections this is the linear DistFlow estimate of the real
(reactive) flow on line `i`. -/
def downstream (D : Problem n) (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ h : Fin (n + 1), if D.OnPath i h then p h else 0

open Classical in
/-- Linear DistFlow estimate of the squared voltage magnitude at bus `i`. -/
def vhat (D : Problem n) (p q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  D.v0 + 2 * ∑ j : Fin (n + 1),
    if j ≠ 0 ∧ D.OnPath j i then D.r j * D.downstream p j + D.x j * D.downstream q j else 0

/-- Feasibility for the relaxed problem: power balance, the voltage drop law,
the second-order cone constraint in place of the current equation, the injection
sets, the voltage lower limit, and the voltage upper limit applied to the linear
estimate. -/
structure Feasible (D : Problem n) (w : Point n) : Prop where
  balanceP : ∀ i, i ≠ 0 → w.P i = w.p i + D.recvP w i
  balanceQ : ∀ i, i ≠ 0 → w.Q i = w.q i + D.recvQ w i
  rootP : 0 = w.p 0 + D.recvP w 0
  rootQ : 0 = w.q 0 + D.recvQ w 0
  v_root : w.v 0 = D.v0
  voltage : ∀ i, i ≠ 0 →
    w.v i - w.v (D.parent i) =
      2 * (D.r i * w.P i + D.x i * w.Q i) - (D.r i ^ 2 + D.x i ^ 2) * w.ell i
  cone : ∀ i, i ≠ 0 → w.P i ^ 2 + w.Q i ^ 2 ≤ w.ell i * w.v i
  inj_mem : ∀ i, i ≠ 0 → (w.p i, w.q i) ∈ D.inj i
  v_lo : ∀ i, i ≠ 0 → D.vlo i ≤ w.v i
  vhat_hi : ∀ i, i ≠ 0 → D.vhat w.p w.q i ≤ D.vhi i

/-- Total generation cost. -/
def total (D : Problem n) (w : Point n) : ℝ :=
  ∑ i : Fin (n + 1), D.cost i (w.p i)

/-- `w` solves the relaxed problem. -/
def Optimal (D : Problem n) (w : Point n) : Prop :=
  D.Feasible w ∧ ∀ w' : Point n, D.Feasible w' → D.total w ≤ D.total w'

/-- The map `y ↦ A i * y`, where `A i = 1 - (2 / vlo i) * u i * c i`, `u i` is
the column `(r i, x i)` and `c i` is the row of the positive parts of the linear
flow estimates on line `i` at the injection upper bounds. -/
def step (D : Problem n) (i : Fin (n + 1)) (y : ℝ × ℝ) : ℝ × ℝ :=
  let c := 2 / D.vlo i *
    (max (D.downstream D.pbar i) 0 * y.1 + max (D.downstream D.qbar i) 0 * y.2)
  (y.1 - c * D.r i, y.2 - c * D.x i)

/-- `chain t j` is `A a_j * ⋯ * A a_1 * u t`, where `a_k` is the `k`-th bus above `t`. -/
def chain (D : Problem n) (t : Fin (n + 1)) : ℕ → ℝ × ℝ
  | 0 => (D.r t, D.x t)
  | j + 1 => D.step (D.parent^[j + 1] t) (D.chain t j)

/-- Every product `A a_j * ⋯ * A a_1 * u t` along a path that stays below the
substation has strictly positive entries. -/
def C1 (D : Problem n) : Prop :=
  ∀ t : Fin (n + 1), t ≠ 0 → ∀ j : ℕ, D.parent^[j] t ≠ 0 →
    0 < (D.chain t j).1 ∧ 0 < (D.chain t j).2

end Problem

end RadialOpf
