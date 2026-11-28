import RadialOpf.Model

/-!
A concrete network on which every hypothesis of `socp_exact` holds: condition C1
is satisfied and the relaxed problem has a solution.
-/

open Finset

noncomputable section

namespace RadialOpf

/-- Two buses. One line of resistance 1 and reactance 1 joins the substation, at
squared voltage 5, to a bus with a fixed load of 1 and no reactive demand. The
cost is the real power drawn at the substation. -/
def exD : Problem 1 where
  parent := fun _ => 0
  parent_zero := rfl
  parent_lt := fun i hi => Fin.pos_iff_ne_zero.mpr hi
  r := fun _ => 1
  x := fun _ => 1
  r_pos := fun _ _ => one_pos
  x_pos := fun _ _ => one_pos
  v0 := 5
  vlo := fun _ => 1
  vhi := fun _ => 3
  vlo_pos := fun _ _ => one_pos
  inj := fun _ => {((-1 : ℝ), (0 : ℝ))}
  pbar := fun _ => -1
  qbar := fun _ => 0
  inj_le := by
    intro i _ s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨le_rfl, le_rfl⟩
  cost := fun i x => if i = 0 then x else 0
  cost_zero_strictMono := by
    intro a b hab
    simpa using hab

/-- The operating point with squared line current 1/2 and squared voltage 2 at the load bus. -/
def exW : Point 1 where
  p := fun i => if i = 0 then 3 / 2 else -1
  q := fun i => if i = 0 then 1 / 2 else 0
  P := fun _ => -1
  Q := fun _ => 0
  ell := fun _ => 1 / 2
  v := fun i => if i = 0 then 5 else 2

theorem ne_zero_eq_one : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide

theorem ex_recvP (w : Point 1) : exD.recvP w 0 = w.P 1 - w.ell 1 ∧ exD.recvP w 1 = 0 := by
  constructor <;> simp [Problem.recvP, exD, Fin.sum_univ_two]

theorem ex_recvQ (w : Point 1) : exD.recvQ w 0 = w.Q 1 - w.ell 1 ∧ exD.recvQ w 1 = 0 := by
  constructor <;> simp [Problem.recvQ, exD, Fin.sum_univ_two]

theorem ex_iter_zero (k : ℕ) : exD.parent^[k] 0 = 0 := Function.iterate_fixed rfl k

theorem ex_not_onPath : ¬ exD.OnPath 1 0 := by
  rintro ⟨k, hk⟩
  rw [ex_iter_zero] at hk
  exact absurd hk (by decide)

theorem ex_onPath : exD.OnPath 1 1 := ⟨0, rfl⟩

open Classical in
theorem ex_downstream (f : Fin 2 → ℝ) : exD.downstream f 1 = f 1 := by
  unfold Problem.downstream
  rw [Fin.sum_univ_two, ite_eq_right ex_not_onPath, ite_eq_left ex_onPath, zero_add]

open Classical in
theorem ex_vhat (p q : Fin 2 → ℝ) : exD.vhat p q 1 = 5 + 2 * (p 1 + q 1) := by
  unfold Problem.vhat
  rw [Fin.sum_univ_two, ite_eq_right (fun h => h.1 rfl), ite_eq_left ⟨by decide, ex_onPath⟩,
    ex_downstream, ex_downstream]
  show (5 : ℝ) + 2 * (0 + (1 * p 1 + 1 * q 1)) = 5 + 2 * (p 1 + q 1)
  ring

theorem exD_C1 : exD.C1 := by
  intro t _ j hj
  cases j with
  | zero => exact ⟨one_pos, one_pos⟩
  | succ j =>
    exact absurd
      (show exD.parent^[j + 1] t = 0 from (Function.iterate_succ_apply' _ _ _).trans rfl) hj

theorem exW_feasible : exD.Feasible exW := by
  obtain ⟨hP0, hP1⟩ := ex_recvP exW
  obtain ⟨hQ0, hQ1⟩ := ex_recvQ exW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; obtain rfl := ne_zero_eq_one i hi; rw [hP1]; norm_num [exW]
  · intro i hi; obtain rfl := ne_zero_eq_one i hi; rw [hQ1]; norm_num [exW]
  · rw [hP0]; norm_num [exW]
  · rw [hQ0]; norm_num [exW]
  · norm_num [exW, exD]
  · intro i hi; obtain rfl := ne_zero_eq_one i hi; norm_num [exW, exD]
  · intro i hi; obtain rfl := ne_zero_eq_one i hi; norm_num [exW]
  · intro i hi; obtain rfl := ne_zero_eq_one i hi; norm_num [exW, exD]
  · intro i hi; obtain rfl := ne_zero_eq_one i hi; norm_num [exW, exD]
  · intro i hi; obtain rfl := ne_zero_eq_one i hi; rw [ex_vhat]; norm_num [exW, exD]

theorem exW_optimal : exD.Optimal exW := by
  refine ⟨exW_feasible, ?_⟩
  intro w' hw'
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨hP0, hP1⟩ := ex_recvP w'
  obtain ⟨hQ0, hQ1⟩ := ex_recvQ w'
  have hinj : (w'.p 1, w'.q 1) = ((-1 : ℝ), (0 : ℝ)) := hw'.inj_mem 1 h1
  have hp1 : w'.p 1 = -1 := congrArg Prod.fst hinj
  have hq1 : w'.q 1 = 0 := congrArg Prod.snd hinj
  have hbP := hw'.balanceP 1 h1
  have hbQ := hw'.balanceQ 1 h1
  have hroot := hw'.rootP
  rw [hP1] at hbP
  rw [hQ1] at hbQ
  rw [hP0] at hroot
  have hP : w'.P 1 = -1 := by linarith
  have hQ : w'.Q 1 = 0 := by linarith
  have hvolt : w'.v 1 - w'.v 0 = 2 * (1 * w'.P 1 + 1 * w'.Q 1) - (1 ^ 2 + 1 ^ 2) * w'.ell 1 :=
    hw'.voltage 1 h1
  have hv0 : w'.v 0 = 5 := hw'.v_root
  have hcone := hw'.cone 1 h1
  have hvv : w'.v 1 = 3 - 2 * w'.ell 1 := by linarith
  rw [hP, hQ, hvv] at hcone
  have hl : (1 / 2 : ℝ) ≤ w'.ell 1 := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - 2 * w'.ell 1)
      (by linarith : (0 : ℝ) < 1 - w'.ell 1)]
  have htot : ∀ w : Point 1, exD.total w = w.p 0 := by
    intro w; simp [Problem.total, exD]
  rw [htot, htot]
  have hex : exW.p 0 = 3 / 2 := by norm_num [exW]
  rw [hex]
  linarith

/-- The hypotheses of `socp_exact` hold together on a concrete network. -/
theorem nonvacuous : ∃ (D : Problem 1) (w : Point 1), D.C1 ∧ D.Optimal w :=
  ⟨exD, exW, exD_C1, exW_optimal⟩

end RadialOpf
