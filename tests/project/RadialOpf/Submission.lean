import RadialOpf.Model

namespace RadialOpf

/-- Under condition C1 the relaxation is exact: every solution of the relaxed
problem satisfies the current equation `ell i * v i = P i ^ 2 + Q i ^ 2` on
every line. -/
theorem socp_exact {n : ℕ} (D : Problem n) (hC1 : D.C1) (w : Point n) (hw : D.Optimal w) :
    ∀ i, i ≠ 0 → w.ell i * w.v i = w.P i ^ 2 + w.Q i ^ 2 := by
  sorry

end RadialOpf
