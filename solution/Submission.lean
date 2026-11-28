import RadialOpf.Model

open Finset

noncomputable section

namespace RadialOpf

variable {n : ℕ}

namespace Problem

variable (D : Problem n)

/-! ### The path from a bus to the substation -/

theorem parent_le (i : Fin (n + 1)) : D.parent i ≤ i := by
  by_cases h : i = 0
  · subst h; rw [D.parent_zero]
  · exact (D.parent_lt i h).le

theorem iter_succ (k : ℕ) (t : Fin (n + 1)) :
    D.parent^[k + 1] t = D.parent (D.parent^[k] t) :=
  Function.iterate_succ_apply' D.parent k t

theorem iter_succ_lt {k : ℕ} {t : Fin (n + 1)} (h : D.parent^[k] t ≠ 0) :
    D.parent^[k + 1] t < D.parent^[k] t := by
  rw [D.iter_succ]; exact D.parent_lt _ h

theorem iter_antitone (t : Fin (n + 1)) {j k : ℕ} (h : j ≤ k) :
    D.parent^[k] t ≤ D.parent^[j] t := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [D.iter_succ]; exact (D.parent_le _).trans ih

theorem iter_strict (t : Fin (n + 1)) {j k : ℕ} (h : j < k) (hj : D.parent^[j] t ≠ 0) :
    D.parent^[k] t < D.parent^[j] t :=
  (D.iter_antitone t (Nat.succ_le_of_lt h)).trans_lt (D.iter_succ_lt hj)

theorem iter_inj (t : Fin (n + 1)) {j k : ℕ} (h : D.parent^[j] t = D.parent^[k] t)
    (hj : D.parent^[j] t ≠ 0) : j = k := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact absurd h.symm (D.iter_strict t hlt hj).ne
  · exact heq
  · exact absurd h (D.iter_strict t hgt (h ▸ hj)).ne

theorem iter_eq_zero_of_le (t : Fin (n + 1)) {j k : ℕ} (h : j ≤ k)
    (hj : D.parent^[j] t = 0) : D.parent^[k] t = 0 := by
  have := D.iter_antitone t h
  rw [hj] at this
  exact le_antisymm this (Fin.zero_le _)

theorem iter_succ_inj (t : Fin (n + 1)) {j k : ℕ} (hj : D.parent^[j] t ≠ 0)
    (hk : D.parent^[k] t ≠ 0) (h : D.parent^[j + 1] t = D.parent^[k + 1] t) : j = k := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have h1 := D.iter_antitone t (Nat.succ_le_of_lt hlt)
    have h2 := D.iter_succ_lt hk
    rw [h] at h1
    exact absurd h2 (not_lt.mpr h1)
  · exact heq
  · have h1 := D.iter_antitone t (Nat.succ_le_of_lt hgt)
    have h2 := D.iter_succ_lt hj
    rw [← h] at h1
    exact absurd h2 (not_lt.mpr h1)

theorem exists_iter_eq_zero (t : Fin (n + 1)) : ∃ k, D.parent^[k] t = 0 := by
  have key : ∀ k, D.parent^[k] t = 0 ∨ (D.parent^[k] t : ℕ) + k ≤ (t : ℕ) := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      by_cases h0 : D.parent^[k] t = 0
      · left; exact D.iter_eq_zero_of_le t (Nat.le_succ k) h0
      · right
        have h1 : (D.parent^[k + 1] t : ℕ) < (D.parent^[k] t : ℕ) := D.iter_succ_lt h0
        have h2 := ih.resolve_left h0
        omega
  rcases key ((t : ℕ) + 1) with h | h
  · exact ⟨_, h⟩
  · omega

theorem onPath_self (i : Fin (n + 1)) : D.OnPath i i := ⟨0, rfl⟩

theorem onPath_le {i h : Fin (n + 1)} (hp : D.OnPath i h) : i ≤ h := by
  obtain ⟨k, rfl⟩ := hp
  exact D.iter_antitone h (Nat.zero_le k)

theorem onPath_parent {i h : Fin (n + 1)} (hp : D.OnPath i (D.parent h)) : D.OnPath i h := by
  obtain ⟨k, hk⟩ := hp
  exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem onPath_of_ne {i h : Fin (n + 1)} (hp : D.OnPath i h) (hne : h ≠ i) :
    D.OnPath i (D.parent h) := by
  obtain ⟨k, hk⟩ := hp
  cases k with
  | zero => exact absurd hk hne
  | succ k => exact ⟨k, by rw [← Function.iterate_succ_apply]; exact hk⟩

theorem not_onPath_zero {i : Fin (n + 1)} (hi : i ≠ 0) : ¬ D.OnPath i 0 := fun h =>
  hi (le_antisymm (D.onPath_le h) (Fin.zero_le _))

/-! ### Flow on a line is at most the sum of the injections it supplies -/

open Classical in
theorem flow_le (i : Fin (n + 1)) (hi : i ≠ 0) (F f loss : Fin (n + 1) → ℝ)
    (hbal : ∀ h, h ≠ 0 → F h = f h +
      ∑ c : Fin (n + 1), if c ≠ 0 ∧ D.parent c = h then F c - loss c else 0)
    (hloss : ∀ h, h ≠ 0 → 0 ≤ loss h) :
    F i ≤ D.downstream f i := by
  set S : Finset (Fin (n + 1)) := univ.filter (fun h => D.OnPath i h) with hS
  have hmem : ∀ h, h ∈ S ↔ D.OnPath i h := by intro h; simp [hS]
  have hiS : i ∈ S := (hmem i).mpr (D.onPath_self i)
  have hS0 : ∀ h ∈ S, h ≠ 0 := by
    rintro h hh rfl
    exact D.not_onPath_zero hi ((hmem _).mp hh)
  have hdown : D.downstream f i = ∑ h ∈ S, f h := by
    simp only [downstream, hS, Finset.sum_filter]
  have hiff : ∀ c : Fin (n + 1), (c ≠ 0 ∧ D.parent c ∈ S) ↔ c ∈ S.erase i := by
    intro c
    rw [Finset.mem_erase, hmem, hmem]
    constructor
    · rintro ⟨hc0, hp⟩
      refine ⟨?_, D.onPath_parent hp⟩
      rintro rfl
      exact absurd (D.parent_lt c hc0) (not_lt.mpr (D.onPath_le hp))
    · rintro ⟨hci, hp⟩
      refine ⟨?_, D.onPath_of_ne hp hci⟩
      rintro rfl
      exact D.not_onPath_zero hi hp
  have hinner : ∀ c : Fin (n + 1),
      (∑ h ∈ S, if c ≠ 0 ∧ D.parent c = h then F c - loss c else 0)
        = if c ∈ S.erase i then F c - loss c else 0 := by
    intro c
    by_cases hc : c ∈ S.erase i
    · obtain ⟨hc0, hp⟩ := (hiff c).mpr hc
      rw [ite_eq_left hc, Finset.sum_eq_single (D.parent c)]
      · rw [ite_eq_left ⟨hc0, rfl⟩]
      · intro b _ hb
        rw [ite_eq_right]
        rintro ⟨_, h⟩
        exact hb h.symm
      · intro h; exact absurd hp h
    · rw [ite_eq_right hc]
      apply Finset.sum_eq_zero
      intro h hh
      rw [ite_eq_right]
      rintro ⟨hc0, hp⟩
      exact hc ((hiff c).mp ⟨hc0, hp ▸ hh⟩)
  have h1 : ∑ h ∈ S, F h = ∑ h ∈ S, f h + ∑ c ∈ S.erase i, (F c - loss c) := by
    have h0 : ∑ h ∈ S, F h = ∑ h ∈ S, (f h +
        ∑ c : Fin (n + 1), if c ≠ 0 ∧ D.parent c = h then F c - loss c else 0) :=
      Finset.sum_congr rfl (fun h hh => hbal h (hS0 h hh))
    rw [h0, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    rw [Finset.sum_congr rfl (fun c _ => hinner c), Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∑ h ∈ S, F h = F i + ∑ c ∈ S.erase i, F c :=
    (Finset.add_sum_erase S F hiS).symm
  have h3 : 0 ≤ ∑ c ∈ S.erase i, loss c :=
    Finset.sum_nonneg (fun c hc => hloss c (hS0 c (Finset.mem_of_mem_erase hc)))
  rw [Finset.sum_sub_distrib] at h1
  rw [hdown]
  linarith

open Classical in
theorem downstream_mono (i : Fin (n + 1)) (hi : i ≠ 0) (f g : Fin (n + 1) → ℝ)
    (h : ∀ j, j ≠ 0 → f j ≤ g j) : D.downstream f i ≤ D.downstream g i := by
  unfold downstream
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : D.OnPath i j
  · rw [ite_eq_left hj, ite_eq_left hj]
    apply h
    rintro rfl
    exact D.not_onPath_zero hi hj
  · rw [ite_eq_right hj, ite_eq_right hj]

open Classical in
theorem downstream_congr (i : Fin (n + 1)) (hi : i ≠ 0) (f g : Fin (n + 1) → ℝ)
    (h : ∀ j, j ≠ 0 → f j = g j) : D.downstream f i = D.downstream g i :=
  le_antisymm (D.downstream_mono i hi f g fun j hj => (h j hj).le)
    (D.downstream_mono i hi g f fun j hj => (h j hj).ge)

/-! ### Sums along the path from a bus to the substation -/

open Classical in
/-- Sum of `g` over the lines on the path from bus `i` to the substation. -/
def pathSum (g : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin (n + 1), if j ≠ 0 ∧ D.OnPath j i then g j else 0

open Classical in
theorem pathSum_zero (g : Fin (n + 1) → ℝ) : D.pathSum g 0 = 0 := by
  unfold pathSum
  apply Finset.sum_eq_zero
  intro j _
  rw [ite_eq_right]
  rintro ⟨hj, hp⟩
  exact D.not_onPath_zero hj hp

open Classical in
theorem pathSum_succ (g : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hi : i ≠ 0) :
    D.pathSum g i = g i + D.pathSum g (D.parent i) := by
  unfold pathSum
  have key : ∀ j : Fin (n + 1), (if j ≠ 0 ∧ D.OnPath j i then g j else 0)
      = (if j = i then g j else 0) + (if j ≠ 0 ∧ D.OnPath j (D.parent i) then g j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      have hno : ¬ (j ≠ 0 ∧ D.OnPath j (D.parent j)) := by
        rintro ⟨_, hp⟩
        exact absurd (D.parent_lt j hi) (not_lt.mpr (D.onPath_le hp))
      rw [ite_eq_left ⟨hi, D.onPath_self j⟩, ite_eq_left rfl, ite_eq_right hno, add_zero]
    · rw [ite_eq_right hji, zero_add]
      by_cases hp : j ≠ 0 ∧ D.OnPath j (D.parent i)
      · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, D.onPath_parent hp.2⟩]
      · rw [ite_eq_right hp, ite_eq_right]
        rintro ⟨hj0, hq⟩
        exact hp ⟨hj0, D.onPath_of_ne hq (Ne.symm hji)⟩
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i g, ite_eq_left (Finset.mem_univ i)]

open Classical in
theorem pathSum_nonneg (g : Fin (n + 1) → ℝ) (hg : ∀ j, j ≠ 0 → 0 ≤ g j) (i : Fin (n + 1)) :
    0 ≤ D.pathSum g i := by
  unfold pathSum
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : j ≠ 0 ∧ D.OnPath j i
  · rw [ite_eq_left hj]; exact hg j hj.1
  · rw [ite_eq_right hj]

/-! ### Products of the matrices in condition C1 -/

/-- `ach t j y` applies the maps `step` of the first `j` buses above `t` to `y`. -/
def ach (t : Fin (n + 1)) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, y => y
  | j + 1, y => D.step (D.parent^[j + 1] t) (ach t j y)

theorem chain_eq_ach (t : Fin (n + 1)) (j : ℕ) : D.chain t j = D.ach t j (D.r t, D.x t) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [chain, ach, ih]

theorem step_add_smul (i : Fin (n + 1)) (y z : ℝ × ℝ) (c : ℝ) :
    D.step i (y + c • z) = D.step i y + c • D.step i z := by
  ext <;> simp [step] <;> ring

theorem step_smul (i : Fin (n + 1)) (y : ℝ × ℝ) (c : ℝ) :
    D.step i (c • y) = c • D.step i y := by
  ext <;> simp [step] <;> ring

theorem ach_add_smul (t : Fin (n + 1)) (j : ℕ) (y z : ℝ × ℝ) (c : ℝ) :
    D.ach t j (y + c • z) = D.ach t j y + c • D.ach t j z := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [ach, ih, step_add_smul]

theorem ach_smul (t : Fin (n + 1)) (j : ℕ) (y : ℝ × ℝ) (c : ℝ) :
    D.ach t j (c • y) = c • D.ach t j y := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [ach, ih, step_smul]

theorem ach_shift (t : Fin (n + 1)) (j : ℕ) (y : ℝ × ℝ) :
    D.ach (D.parent t) j (D.step (D.parent t) y) = D.ach t (j + 1) y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : D.parent^[j + 1] (D.parent t) = D.parent^[j + 1 + 1] t :=
      (Function.iterate_succ_apply D.parent (j + 1) t).symm
    calc D.ach (D.parent t) (j + 1) (D.step (D.parent t) y)
        = D.step (D.parent^[j + 1] (D.parent t)) (D.ach (D.parent t) j (D.step (D.parent t) y)) := rfl
      _ = D.step (D.parent^[j + 1 + 1] t) (D.ach t (j + 1) y) := by rw [h, ih]
      _ = D.ach t (j + 1 + 1) y := rfl

/-- Every product of the C1 matrices above `t`, applied to `y`, is positive. -/
def Pos (t : Fin (n + 1)) (y : ℝ × ℝ) : Prop :=
  ∀ j : ℕ, D.parent^[j] t ≠ 0 → 0 < (D.ach t j y).1 ∧ 0 < (D.ach t j y).2

theorem pos_of_C1 (hC1 : D.C1) (t : Fin (n + 1)) (ht : t ≠ 0) : D.Pos t (D.r t, D.x t) := by
  intro j hj
  rw [← D.chain_eq_ach]
  exact hC1 t ht j hj

theorem Pos.smul {t : Fin (n + 1)} {y : ℝ × ℝ} (h : D.Pos t y) {c : ℝ} (hc : 0 < c) :
    D.Pos t (c • y) := by
  intro j hj
  rw [D.ach_smul]
  obtain ⟨h1, h2⟩ := h j hj
  exact ⟨by simpa using mul_pos hc h1, by simpa using mul_pos hc h2⟩

theorem Pos.add_smul {t : Fin (n + 1)} {y z : ℝ × ℝ} (hy : D.Pos t y) (hz : D.Pos t z)
    {c : ℝ} (hc : 0 ≤ c) : D.Pos t (y + c • z) := by
  intro j hj
  rw [D.ach_add_smul]
  obtain ⟨h1, h2⟩ := hy j hj
  obtain ⟨h3, h4⟩ := hz j hj
  constructor
  · have := mul_nonneg hc h3.le
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  · have := mul_nonneg hc h4.le
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith

theorem Pos.shift {t : Fin (n + 1)} {y : ℝ × ℝ} (h : D.Pos t y) :
    D.Pos (D.parent t) (D.step (D.parent t) y) := by
  intro j hj
  rw [D.ach_shift]
  apply h (j + 1)
  rwa [Function.iterate_succ_apply]

/-! ### The second operating point -/

section Construction

variable (w : Point n) (m : Fin (n + 1))

/-- Changes of real flow, reactive flow and squared current on the line of the
`k`-th bus above `m`. -/
def dseq : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 0, (w.P m ^ 2 + w.Q m ^ 2) / w.v m - w.ell m)
  | k + 1 =>
    let i := D.parent^[k + 1] m
    let j := D.parent^[k] m
    let dP := (dseq k).1 - D.r j * (dseq k).2.2
    let dQ := (dseq k).2.1 - D.x j * (dseq k).2.2
    (dP, dQ, ((w.P i + dP) ^ 2 + (w.Q i + dQ) ^ 2) / w.v i - w.ell i)

def dP (k : ℕ) : ℝ := (D.dseq w m k).1

def dQ (k : ℕ) : ℝ := (D.dseq w m k).2.1

def dL (k : ℕ) : ℝ := (D.dseq w m k).2.2

theorem dP_zero : D.dP w m 0 = 0 := rfl

theorem dQ_zero : D.dQ w m 0 = 0 := rfl

theorem dL_zero : D.dL w m 0 = (w.P m ^ 2 + w.Q m ^ 2) / w.v m - w.ell m := rfl

theorem dP_succ (k : ℕ) :
    D.dP w m (k + 1) = D.dP w m k - D.r (D.parent^[k] m) * D.dL w m k := rfl

theorem dQ_succ (k : ℕ) :
    D.dQ w m (k + 1) = D.dQ w m k - D.x (D.parent^[k] m) * D.dL w m k := rfl

theorem dL_succ (k : ℕ) :
    D.dL w m (k + 1) = ((w.P (D.parent^[k + 1] m) + D.dP w m (k + 1)) ^ 2
      + (w.Q (D.parent^[k + 1] m) + D.dQ w m (k + 1)) ^ 2) / w.v (D.parent^[k + 1] m)
      - w.ell (D.parent^[k + 1] m) := rfl

theorem dL_eq (k : ℕ) :
    w.ell (D.parent^[k] m) + D.dL w m k =
      ((w.P (D.parent^[k] m) + D.dP w m k) ^ 2 + (w.Q (D.parent^[k] m) + D.dQ w m k) ^ 2)
        / w.v (D.parent^[k] m) := by
  cases k with
  | zero =>
    rw [D.dL_zero, D.dP_zero, D.dQ_zero]
    simp only [Function.iterate_zero, id_eq, add_zero]
    ring
  | succ k =>
    rw [D.dL_succ]
    ring

open Classical in
/-- The value `f k` at the `k`-th bus above `m`, and zero at buses off the path. -/
def lift (f : ℕ → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : D.OnPath i m then f h.choose else 0

open Classical in
theorem lift_path (f : ℕ → ℝ) {k : ℕ} (hk : D.parent^[k] m ≠ 0) :
    D.lift m f (D.parent^[k] m) = f k := by
  have h : D.OnPath (D.parent^[k] m) m := ⟨k, rfl⟩
  have hc : D.parent^[h.choose] m = D.parent^[k] m := h.choose_spec
  have hk' : h.choose = k := D.iter_inj m hc (by rw [hc]; exact hk)
  unfold lift
  rw [dite_eq_left h, hk']

open Classical in
theorem lift_off (f : ℕ → ℝ) {i : Fin (n + 1)} (h : ¬ D.OnPath i m) : D.lift m f i = 0 := by
  unfold lift
  rw [dite_eq_right h]

theorem sum_children_path (f : Fin (n + 1) → ℝ) (hf : ∀ c, ¬ D.OnPath c m → f c = 0)
    {k : ℕ} (hk : D.parent^[k] m ≠ 0) :
    (∑ c : Fin (n + 1), if c ≠ 0 ∧ D.parent c = D.parent^[k + 1] m then f c else 0)
      = f (D.parent^[k] m) := by
  rw [Finset.sum_eq_single (D.parent^[k] m)]
  · rw [ite_eq_left ⟨hk, (D.iter_succ k m).symm⟩]
  · intro c _ hc
    by_cases hcond : c ≠ 0 ∧ D.parent c = D.parent^[k + 1] m
    · rw [ite_eq_left hcond]
      by_contra hfc
      have hon : D.OnPath c m := by
        by_contra hno; exact hfc (hf c hno)
      obtain ⟨j, rfl⟩ := hon
      have hjk : j = k :=
        D.iter_succ_inj m hcond.1 hk (by rw [D.iter_succ j m]; exact hcond.2)
      exact hc (by rw [hjk])
    · rw [ite_eq_right hcond]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_children_off (f : Fin (n + 1) → ℝ) (hf : ∀ c, ¬ D.OnPath c m → f c = 0)
    (i : Fin (n + 1)) (hi : ∀ k, D.parent^[k] m ≠ 0 → D.parent^[k + 1] m ≠ i) :
    (∑ c : Fin (n + 1), if c ≠ 0 ∧ D.parent c = i then f c else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  by_cases hcond : c ≠ 0 ∧ D.parent c = i
  · rw [ite_eq_left hcond]
    by_contra hfc
    have hon : D.OnPath c m := by
      by_contra hno; exact hfc (hf c hno)
    obtain ⟨j, rfl⟩ := hon
    exact hi j hcond.1 (by rw [D.iter_succ j m]; exact hcond.2)
  · rw [ite_eq_right hcond]

/-- A quantity that changes along the path by `d (k + 1) = d k - ρ * dL k`
satisfies the balance equation of the changes at every bus. -/
theorem lift_balance (d : ℕ → ℝ) (ρ : Fin (n + 1) → ℝ) (h0 : d 0 = 0)
    (hs : ∀ k, d (k + 1) = d k - ρ (D.parent^[k] m) * D.dL w m k)
    (i : Fin (n + 1)) (hi : i ≠ 0) :
    D.lift m d i = ∑ c : Fin (n + 1), if c ≠ 0 ∧ D.parent c = i then
      D.lift m d c - ρ c * D.lift m (D.dL w m) c else 0 := by
  have hf : ∀ c, ¬ D.OnPath c m →
      (fun c => D.lift m d c - ρ c * D.lift m (D.dL w m) c) c = 0 := by
    intro c hc
    show D.lift m d c - ρ c * D.lift m (D.dL w m) c = 0
    rw [D.lift_off m d hc, D.lift_off m _ hc]; ring
  by_cases hon : D.OnPath i m
  · obtain ⟨k, rfl⟩ := hon
    cases k with
    | zero =>
      have hsum := D.sum_children_off m _ hf (D.parent^[0] m) (fun k hk =>
        ((D.iter_succ_lt hk).trans_le (D.iter_antitone m (Nat.zero_le k))).ne)
      rw [D.lift_path m d hi, h0]
      exact hsum.symm
    | succ k =>
      have hk : D.parent^[k] m ≠ 0 := fun h => hi (D.iter_eq_zero_of_le m (Nat.le_succ k) h)
      have hsum := D.sum_children_path m _ hf hk
      rw [D.lift_path m d hi, hs k]
      rw [← D.lift_path m d hk, ← D.lift_path m (D.dL w m) hk]
      exact hsum.symm
  · have hsum := D.sum_children_off m _ hf i (fun k _ heq => hon ⟨k + 1, heq⟩)
    rw [D.lift_off m d hon]
    exact hsum.symm

/-- Change of the voltage drop on line `j`. -/
def gdrop (j : Fin (n + 1)) : ℝ :=
  2 * (D.r j * D.lift m (D.dP w m) j + D.x j * D.lift m (D.dQ w m) j)
    - (D.r j ^ 2 + D.x j ^ 2) * D.lift m (D.dL w m) j

/-- The flows, currents and voltages of the second point, with the injections of `w`. -/
def pt1 : Point n where
  p := w.p
  q := w.q
  P := fun i => w.P i + D.lift m (D.dP w m) i
  Q := fun i => w.Q i + D.lift m (D.dQ w m) i
  ell := fun i => w.ell i + D.lift m (D.dL w m) i
  v := fun i => w.v i + D.pathSum (D.gdrop w m) i

/-- The second point: `pt1` with the substation injection that balances it. -/
def pt2 : Point n where
  p := Function.update w.p 0 (-(D.recvP (D.pt1 w m) 0))
  q := Function.update w.q 0 (-(D.recvQ (D.pt1 w m) 0))
  P := (D.pt1 w m).P
  Q := (D.pt1 w m).Q
  ell := (D.pt1 w m).ell
  v := (D.pt1 w m).v

theorem recvP_pt1 (i : Fin (n + 1)) :
    D.recvP (D.pt1 w m) i = D.recvP w i + ∑ c : Fin (n + 1),
      if c ≠ 0 ∧ D.parent c = i then
        D.lift m (D.dP w m) c - D.r c * D.lift m (D.dL w m) c else 0 := by
  simp only [recvP, pt1]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> ring

theorem recvQ_pt1 (i : Fin (n + 1)) :
    D.recvQ (D.pt1 w m) i = D.recvQ w i + ∑ c : Fin (n + 1),
      if c ≠ 0 ∧ D.parent c = i then
        D.lift m (D.dQ w m) c - D.x c * D.lift m (D.dL w m) c else 0 := by
  simp only [recvQ, pt1]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> ring

theorem pt1_balanceP (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    (D.pt1 w m).P i = (D.pt1 w m).p i + D.recvP (D.pt1 w m) i := by
  have h1 := hw.balanceP i hi
  have h2 := D.lift_balance w m (D.dP w m) D.r (D.dP_zero w m) (D.dP_succ w m) i hi
  rw [D.recvP_pt1]
  show w.P i + D.lift m (D.dP w m) i = w.p i + _
  linarith

theorem pt1_balanceQ (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    (D.pt1 w m).Q i = (D.pt1 w m).q i + D.recvQ (D.pt1 w m) i := by
  have h1 := hw.balanceQ i hi
  have h2 := D.lift_balance w m (D.dQ w m) D.x (D.dQ_zero w m) (D.dQ_succ w m) i hi
  rw [D.recvQ_pt1]
  show w.Q i + D.lift m (D.dQ w m) i = w.q i + _
  linarith

theorem v_pos (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) : 0 < w.v i :=
  lt_of_lt_of_le (D.vlo_pos i hi) (hw.v_lo i hi)

theorem ell_nonneg (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) : 0 ≤ w.ell i := by
  have hv := D.v_pos w hw i hi
  have hc := hw.cone i hi
  by_contra hneg
  rw [not_le] at hneg
  have := mul_neg_of_neg_of_pos hneg hv
  linarith [sq_nonneg (w.P i), sq_nonneg (w.Q i)]

/-- At every bus the second point satisfies the cone constraint with the voltage of `w`. -/
theorem pt1_cone_old (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    (D.pt1 w m).P i ^ 2 + (D.pt1 w m).Q i ^ 2 ≤ (D.pt1 w m).ell i * w.v i := by
  have hv := D.v_pos w hw i hi
  show (w.P i + D.lift m (D.dP w m) i) ^ 2 + (w.Q i + D.lift m (D.dQ w m) i) ^ 2
    ≤ (w.ell i + D.lift m (D.dL w m) i) * w.v i
  by_cases hon : D.OnPath i m
  · obtain ⟨k, rfl⟩ := hon
    rw [D.lift_path m _ hi, D.lift_path m _ hi, D.lift_path m _ hi, D.dL_eq w m k,
      div_mul_cancel₀ _ hv.ne']
  · rw [D.lift_off m _ hon, D.lift_off m _ hon, D.lift_off m _ hon]
    simpa using hw.cone i hi

theorem pt1_ell_nonneg (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    0 ≤ (D.pt1 w m).ell i := by
  have hv := D.v_pos w hw i hi
  have hc := D.pt1_cone_old w m hw i hi
  by_contra hneg
  rw [not_le] at hneg
  have := mul_neg_of_neg_of_pos hneg hv
  linarith [sq_nonneg ((D.pt1 w m).P i), sq_nonneg ((D.pt1 w m).Q i)]

/-! ### Flow bounds for both points -/

theorem down_le_pbar (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    D.downstream w.p i ≤ max (D.downstream D.pbar i) 0 :=
  (D.downstream_mono i hi w.p D.pbar
    (fun j hj => (D.inj_le j hj _ (hw.inj_mem j hj)).1)).trans (le_max_left _ _)

theorem down_le_qbar (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    D.downstream w.q i ≤ max (D.downstream D.qbar i) 0 :=
  (D.downstream_mono i hi w.q D.qbar
    (fun j hj => (D.inj_le j hj _ (hw.inj_mem j hj)).2)).trans (le_max_left _ _)

theorem P_le (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    w.P i ≤ max (D.downstream D.pbar i) 0 :=
  (D.flow_le i hi w.P w.p (fun c => D.r c * w.ell c)
    (fun h hh => hw.balanceP h hh)
    (fun h hh => mul_nonneg (D.r_pos h hh).le (D.ell_nonneg w hw h hh))).trans
    (D.down_le_pbar w hw i hi)

theorem Q_le (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    w.Q i ≤ max (D.downstream D.qbar i) 0 :=
  (D.flow_le i hi w.Q w.q (fun c => D.x c * w.ell c)
    (fun h hh => hw.balanceQ h hh)
    (fun h hh => mul_nonneg (D.x_pos h hh).le (D.ell_nonneg w hw h hh))).trans
    (D.down_le_qbar w hw i hi)

theorem pt1_P_le (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    (D.pt1 w m).P i ≤ max (D.downstream D.pbar i) 0 :=
  (D.flow_le i hi (D.pt1 w m).P w.p (fun c => D.r c * (D.pt1 w m).ell c)
    (fun h hh => D.pt1_balanceP w m hw h hh)
    (fun h hh => mul_nonneg (D.r_pos h hh).le (D.pt1_ell_nonneg w m hw h hh))).trans
    (D.down_le_pbar w hw i hi)

theorem pt1_Q_le (hw : D.Feasible w) (i : Fin (n + 1)) (hi : i ≠ 0) :
    (D.pt1 w m).Q i ≤ max (D.downstream D.qbar i) 0 :=
  (D.flow_le i hi (D.pt1 w m).Q w.q (fun c => D.x c * (D.pt1 w m).ell c)
    (fun h hh => D.pt1_balanceQ w m hw h hh)
    (fun h hh => mul_nonneg (D.x_pos h hh).le (D.pt1_ell_nonneg w m hw h hh))).trans
    (D.down_le_qbar w hw i hi)

end Construction

/-! ### The second point is feasible and cheaper -/

theorem c_nonneg {P Q v vlo ell y1 y2 BP BQ : ℝ} (hv : 0 < v) (hvlo : 0 < vlo)
    (hvle : vlo ≤ v) (he : ell * v = P ^ 2 + Q ^ 2) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hP : P ≤ BP) (hP' : P + y1 ≤ BP) (hQ : Q ≤ BQ) (hQ' : Q + y2 ≤ BQ)
    (hBP : 0 ≤ BP) (hBQ : 0 ≤ BQ) :
    0 ≤ 2 / vlo * (BP * y1 + BQ * y2) - (((P + y1) ^ 2 + (Q + y2) ^ 2) / v - ell) := by
  have hT0 : 0 ≤ BP * y1 + BQ * y2 :=
    add_nonneg (mul_nonneg hBP hy1.le) (mul_nonneg hBQ hy2.le)
  have hT : (2 * P + y1) * y1 + (2 * Q + y2) * y2 ≤ 2 * (BP * y1 + BQ * y2) := by
    have h2P : 2 * P + y1 ≤ 2 * BP := by
      have h := add_le_add hP hP'
      linarith
    have h2Q : 2 * Q + y2 ≤ 2 * BQ := by
      have h := add_le_add hQ hQ'
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2P hy1.le, mul_le_mul_of_nonneg_right h2Q hy2.le]
  set a : ℝ := ((P + y1) ^ 2 + (Q + y2) ^ 2) / v - ell with ha
  have hav : a * v = (2 * P + y1) * y1 + (2 * Q + y2) * y2 := by
    rw [ha, sub_mul, div_mul_cancel₀ _ hv.ne', he]; ring
  have havlo : a * vlo ≤ 2 * (BP * y1 + BQ * y2) := by
    rcases le_or_gt a 0 with h | h
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h hvlo.le]
    · nlinarith [mul_le_mul_of_nonneg_left hvle h.le]
  have h1 : a ≤ 2 * (BP * y1 + BQ * y2) / vlo := (le_div_iff₀ hvlo).mpr havlo
  have h2 : 2 * (BP * y1 + BQ * y2) / vlo = 2 / vlo * (BP * y1 + BQ * y2) := by ring
  linarith

section Improve

variable (w : Point n) (m : Fin (n + 1))

/-- `w` is feasible and `m` is the first line on which the current equation fails. -/
structure Bad : Prop where
  hC1 : D.C1
  hw : D.Feasible w
  hm : m ≠ 0
  hviol : w.P m ^ 2 + w.Q m ^ 2 < w.ell m * w.v m
  heq : ∀ i, i ≠ 0 → i < m → w.ell i * w.v i = w.P i ^ 2 + w.Q i ^ 2

theorem pos_seq (hb : D.Bad w m) (k : ℕ) :
    D.parent^[k] m ≠ 0 → D.Pos (D.parent^[k] m) (D.dP w m (k + 1), D.dQ w m (k + 1)) := by
  have hw := hb.hw
  induction k with
  | zero =>
    intro _
    have hv : 0 < w.v m := D.v_pos w hw m hb.hm
    have hd : D.dL w m 0 < 0 := by
      rw [D.dL_zero, sub_neg, div_lt_iff₀ hv]; exact hb.hviol
    have hrw : (D.dP w m (0 + 1), D.dQ w m (0 + 1)) = (-(D.dL w m 0)) • (D.r m, D.x m) := by
      rw [D.dP_succ, D.dQ_succ, D.dP_zero, D.dQ_zero]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Function.iterate_zero,
        id_eq] <;> ring
    rw [hrw]
    exact Pos.smul D (D.pos_of_C1 hb.hC1 m hb.hm) (neg_pos.mpr hd)
  | succ k ih =>
    intro hk1
    have hk : D.parent^[k] m ≠ 0 := fun h => hk1 (D.iter_eq_zero_of_le m (Nat.le_succ k) h)
    have ihk := ih hk
    have hy : 0 < D.dP w m (k + 1) ∧ 0 < D.dQ w m (k + 1) := ihk 0 hk
    have hlt : D.parent^[k + 1] m < m := D.iter_strict m (Nat.succ_pos k) hb.hm
    have hP' : w.P (D.parent^[k + 1] m) + D.dP w m (k + 1)
        ≤ max (D.downstream D.pbar (D.parent^[k + 1] m)) 0 := by
      have h := D.pt1_P_le w m hw _ hk1
      have h2 : (D.pt1 w m).P (D.parent^[k + 1] m)
          = w.P (D.parent^[k + 1] m) + D.lift m (D.dP w m) (D.parent^[k + 1] m) := rfl
      rw [h2, D.lift_path m _ hk1] at h
      exact h
    have hQ' : w.Q (D.parent^[k + 1] m) + D.dQ w m (k + 1)
        ≤ max (D.downstream D.qbar (D.parent^[k + 1] m)) 0 := by
      have h := D.pt1_Q_le w m hw _ hk1
      have h2 : (D.pt1 w m).Q (D.parent^[k + 1] m)
          = w.Q (D.parent^[k + 1] m) + D.lift m (D.dQ w m) (D.parent^[k + 1] m) := rfl
      rw [h2, D.lift_path m _ hk1] at h
      exact h
    have hc := c_nonneg (D.v_pos w hw _ hk1) (D.vlo_pos _ hk1) (hw.v_lo _ hk1)
      (hb.heq _ hk1 hlt) hy.1 hy.2 (D.P_le w hw _ hk1) hP' (D.Q_le w hw _ hk1) hQ'
      (le_max_right _ _) (le_max_right _ _)
    rw [← D.dL_succ w m k] at hc
    have hrw : (D.dP w m (k + 1 + 1), D.dQ w m (k + 1 + 1))
        = D.step (D.parent^[k + 1] m) (D.dP w m (k + 1), D.dQ w m (k + 1))
          + (2 / D.vlo (D.parent^[k + 1] m) *
              (max (D.downstream D.pbar (D.parent^[k + 1] m)) 0 * D.dP w m (k + 1)
                + max (D.downstream D.qbar (D.parent^[k + 1] m)) 0 * D.dQ w m (k + 1))
              - D.dL w m (k + 1)) • (D.r (D.parent^[k + 1] m), D.x (D.parent^[k + 1] m)) := by
      rw [D.dP_succ w m (k + 1), D.dQ_succ w m (k + 1)]
      ext <;> simp only [step, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    have hsh := Pos.shift D ihk
    rw [← D.iter_succ k m] at hsh
    rw [hrw]
    exact Pos.add_smul D hsh (D.pos_of_C1 hb.hC1 _ hk1) hc

theorem dPQ_pos (hb : D.Bad w m) (k : ℕ) (hk : D.parent^[k] m ≠ 0) :
    0 < D.dP w m (k + 1) ∧ 0 < D.dQ w m (k + 1) :=
  D.pos_seq w m hb k hk 0 hk

theorem dPQ_nonneg (hb : D.Bad w m) (k : ℕ) (hk : D.parent^[k] m ≠ 0) :
    0 ≤ D.dP w m k ∧ 0 ≤ D.dQ w m k := by
  cases k with
  | zero => exact ⟨(D.dP_zero w m).ge, (D.dQ_zero w m).ge⟩
  | succ k =>
    have hk' : D.parent^[k] m ≠ 0 := fun h => hk (D.iter_eq_zero_of_le m (Nat.le_succ k) h)
    obtain ⟨h1, h2⟩ := D.dPQ_pos w m hb k hk'
    exact ⟨h1.le, h2.le⟩

theorem gdrop_nonneg (hb : D.Bad w m) (j : Fin (n + 1)) (hj : j ≠ 0) :
    0 ≤ D.gdrop w m j := by
  unfold gdrop
  by_cases hon : D.OnPath j m
  · obtain ⟨k, rfl⟩ := hon
    rw [D.lift_path m _ hj, D.lift_path m _ hj, D.lift_path m _ hj]
    obtain ⟨h1, h2⟩ := D.dPQ_nonneg w m hb k hj
    obtain ⟨h3, h4⟩ := D.dPQ_pos w m hb k hj
    rw [D.dP_succ] at h3
    rw [D.dQ_succ] at h4
    have hr := D.r_pos _ hj
    have hx := D.x_pos _ hj
    nlinarith [mul_nonneg hr.le h1, mul_nonneg hx.le h2, mul_pos hr h3, mul_pos hx h4]
  · rw [D.lift_off m _ hon, D.lift_off m _ hon, D.lift_off m _ hon]
    simp

theorem exists_last (hm : m ≠ 0) :
    ∃ k, D.parent^[k] m ≠ 0 ∧ D.parent^[k + 1] m = 0 := by
  have key : ∀ k, D.parent^[k] m = 0 → ∃ j, D.parent^[j] m ≠ 0 ∧ D.parent^[j + 1] m = 0 := by
    intro k
    induction k with
    | zero => intro h; exact absurd h hm
    | succ k ih =>
      intro h
      by_cases hk : D.parent^[k] m = 0
      · exact ih hk
      · exact ⟨k, hk, h⟩
  obtain ⟨k, hk⟩ := D.exists_iter_eq_zero m
  exact key k hk

theorem pt2_p_zero_lt (hb : D.Bad w m) : (D.pt2 w m).p 0 < w.p 0 := by
  obtain ⟨k, hk, hk1⟩ := D.exists_last m hb.hm
  have hf : ∀ c, ¬ D.OnPath c m →
      (fun c => D.lift m (D.dP w m) c - D.r c * D.lift m (D.dL w m) c) c = 0 := by
    intro c hc
    show D.lift m (D.dP w m) c - D.r c * D.lift m (D.dL w m) c = 0
    rw [D.lift_off m _ hc, D.lift_off m _ hc]; ring
  have hsum := D.sum_children_path m _ hf hk
  rw [hk1] at hsum
  have hval : D.lift m (D.dP w m) (D.parent^[k] m)
      - D.r (D.parent^[k] m) * D.lift m (D.dL w m) (D.parent^[k] m) = D.dP w m (k + 1) := by
    rw [D.lift_path m _ hk, D.lift_path m _ hk, D.dP_succ]
  have hpos := (D.dPQ_pos w m hb k hk).1
  have hroot := hb.hw.rootP
  have hrecv := D.recvP_pt1 w m 0
  show Function.update w.p 0 (-(D.recvP (D.pt1 w m) 0)) 0 < w.p 0
  rw [Function.update_self, hrecv, hsum]
  show -(D.recvP w 0 + (D.lift m (D.dP w m) (D.parent^[k] m)
      - D.r (D.parent^[k] m) * D.lift m (D.dL w m) (D.parent^[k] m))) < w.p 0
  rw [hval]
  linarith

open Classical in
theorem pt2_feasible (hb : D.Bad w m) : D.Feasible (D.pt2 w m) := by
  have hw := hb.hw
  have hdv : ∀ i, 0 ≤ D.pathSum (D.gdrop w m) i :=
    D.pathSum_nonneg _ (D.gdrop_nonneg w m hb)
  have hp : ∀ j, j ≠ 0 → (D.pt2 w m).p j = w.p j := fun j hj => Function.update_of_ne hj _ _
  have hq : ∀ j, j ≠ 0 → (D.pt2 w m).q j = w.q j := fun j hj => Function.update_of_ne hj _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    show (D.pt1 w m).P i = (D.pt2 w m).p i + D.recvP (D.pt1 w m) i
    rw [hp i hi]
    exact D.pt1_balanceP w m hw i hi
  · intro i hi
    show (D.pt1 w m).Q i = (D.pt2 w m).q i + D.recvQ (D.pt1 w m) i
    rw [hq i hi]
    exact D.pt1_balanceQ w m hw i hi
  · show (0 : ℝ) = Function.update w.p 0 (-(D.recvP (D.pt1 w m) 0)) 0 + D.recvP (D.pt1 w m) 0
    rw [Function.update_self]; ring
  · show (0 : ℝ) = Function.update w.q 0 (-(D.recvQ (D.pt1 w m) 0)) 0 + D.recvQ (D.pt1 w m) 0
    rw [Function.update_self]; ring
  · show w.v 0 + D.pathSum (D.gdrop w m) 0 = D.v0
    rw [D.pathSum_zero, add_zero]; exact hw.v_root
  · intro i hi
    show (w.v i + D.pathSum (D.gdrop w m) i)
        - (w.v (D.parent i) + D.pathSum (D.gdrop w m) (D.parent i))
      = 2 * (D.r i * (w.P i + D.lift m (D.dP w m) i) + D.x i * (w.Q i + D.lift m (D.dQ w m) i))
        - (D.r i ^ 2 + D.x i ^ 2) * (w.ell i + D.lift m (D.dL w m) i)
    rw [D.pathSum_succ _ i hi]
    have h := hw.voltage i hi
    unfold gdrop
    linarith
  · intro i hi
    have h1 := D.pt1_cone_old w m hw i hi
    have h2 := D.pt1_ell_nonneg w m hw i hi
    show (D.pt1 w m).P i ^ 2 + (D.pt1 w m).Q i ^ 2
      ≤ (D.pt1 w m).ell i * (w.v i + D.pathSum (D.gdrop w m) i)
    nlinarith [mul_nonneg h2 (hdv i)]
  · intro i hi
    rw [hp i hi, hq i hi]
    exact hw.inj_mem i hi
  · intro i hi
    show D.vlo i ≤ w.v i + D.pathSum (D.gdrop w m) i
    linarith [hw.v_lo i hi, hdv i]
  · intro i hi
    have hvh : D.vhat (D.pt2 w m).p (D.pt2 w m).q i = D.vhat w.p w.q i := by
      unfold vhat
      refine congrArg (fun s => D.v0 + 2 * s) (Finset.sum_congr rfl ?_)
      intro j _
      by_cases hj : j ≠ 0 ∧ D.OnPath j i
      · rw [ite_eq_left hj, ite_eq_left hj, D.downstream_congr j hj.1 _ _ hp,
          D.downstream_congr j hj.1 _ _ hq]
      · rw [ite_eq_right hj, ite_eq_right hj]
    rw [hvh]
    exact hw.vhat_hi i hi

theorem pt2_total_lt (hb : D.Bad w m) : D.total (D.pt2 w m) < D.total w := by
  have key := D.pt2_p_zero_lt w m hb
  unfold total
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : i = 0
    · subst hi
      exact D.cost_zero_strictMono.monotone key.le
    · have : (D.pt2 w m).p i = w.p i := Function.update_of_ne hi _ _
      rw [this]
  · exact ⟨0, Finset.mem_univ _, D.cost_zero_strictMono key⟩

end Improve

end Problem

/-- Under condition C1 the relaxation is exact: every solution of the relaxed
problem satisfies the current equation `ell i * v i = P i ^ 2 + Q i ^ 2` on
every line. -/
theorem socp_exact {n : ℕ} (D : Problem n) (hC1 : D.C1) (w : Point n) (hw : D.Optimal w) :
    ∀ i, i ≠ 0 → w.ell i * w.v i = w.P i ^ 2 + w.Q i ^ 2 := by
  classical
  by_contra hcon
  simp only [not_forall] at hcon
  obtain ⟨i, hi0, hine⟩ := hcon
  let V : Finset (Fin (n + 1)) := Finset.univ.filter
    (fun j => j ≠ 0 ∧ w.ell j * w.v j ≠ w.P j ^ 2 + w.Q j ^ 2)
  have hV : ∀ j, j ∈ V ↔ (j ≠ 0 ∧ w.ell j * w.v j ≠ w.P j ^ 2 + w.Q j ^ 2) := by
    intro j; simp [V]
  obtain ⟨m, hmV, hmin⟩ := V.exists_min_image (fun j => j) ⟨i, (hV i).mpr ⟨hi0, hine⟩⟩
  obtain ⟨hm0, hmne⟩ := (hV m).mp hmV
  have hb : D.Bad w m :=
    { hC1 := hC1
      hw := hw.1
      hm := hm0
      hviol := lt_of_le_of_ne (hw.1.cone m hm0) (Ne.symm hmne)
      heq := by
        intro j hj hjm
        by_contra hne
        exact absurd (hmin j ((hV j).mpr ⟨hj, hne⟩)) (not_le.mpr hjm) }
  exact absurd (hw.2 _ (D.pt2_feasible w m hb)) (not_le.mpr (D.pt2_total_lt w m hb))

end RadialOpf
