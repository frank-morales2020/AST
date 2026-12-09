import AST.RHBlockBound

/-!
# AST.LEFM — the √-sum gap (version 12)

`sqrtGap n = 2√n − Σ_{k ≤ n} 1/√k` lies in `[0, 2]` for every `n`. Each step adds
`2√(n+1) − 2√n − 1/√(n+1)`, which is between `0` and `1/√n − 1/√(n+1)`.
-/

namespace AST.LEFM.RH

/-- `2√n − Σ_{k=1}^{n} 1/√k`. -/
noncomputable def sqrtGap (n : ℕ) : ℝ :=
  2 * Real.sqrt n - ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k

/-- The two elementary inequalities behind the telescoping. -/
theorem sqrt_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : b ^ 2 = a ^ 2 + 1) :
    1 / b ≤ 2 * b - 2 * a ∧ 2 * b - 2 * a ≤ 1 / a := by
  constructor
  · rw [div_le_iff₀ hb]
    nlinarith [sq_nonneg (b - a)]
  · rw [le_div_iff₀ ha]
    nlinarith [sq_nonneg (b - a)]

theorem sqrtGap_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ sqrtGap n ∧ sqrtGap n ≤ 2 - 1 / Real.sqrt n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [sqrtGap, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one]
    norm_num
  | succ n hn ih =>
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hb : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hab : Real.sqrt ((n : ℝ) + 1) ^ 2 = Real.sqrt n ^ 2 + 1 := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    obtain ⟨h1, h2⟩ := sqrt_step _ _ ha hb hab
    have hsum : sqrtGap (n + 1) = sqrtGap n
        + (2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1)) := by
      unfold sqrtGap
      rw [Finset.sum_Icc_succ_top (by omega)]
      first
        | (push_cast; ring)
        | ring
    obtain ⟨ih1, ih2⟩ := ih
    rw [hsum]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    rw [hcast]
    constructor
    · linarith
    · linarith

/-- `|2√n − Σ_{k ≤ n} 1/√k| ≤ 2`. -/
theorem sqrtGap_abs_le (n : ℕ) : |sqrtGap n| ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [sqrtGap]
  · obtain ⟨h1, h2⟩ := sqrtGap_bounds n (by omega)
    have h3 : 0 ≤ 1 / Real.sqrt n := by positivity
    rw [abs_le]
    constructor <;> linarith

end AST.LEFM.RH
