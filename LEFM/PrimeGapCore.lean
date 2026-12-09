import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand

/-!
# AST.LEFM — prime gaps from bounds on `ψ` (core lemmas)

`θ(y) > θ(x)` forces a prime in `(x, y]`; with Mathlib's `ψ − θ ≤ 2√y log y`, a bound `|ψ(n) − n| ≤ A` at
`n = ⌊x⌋, ⌊y⌋` gives a prime in `(x, x + h]` once `h > 1 + 2A + 2√y log y`. Bertrand covers `h ≥ x`.
-/

open Real

namespace AST.LEFM.RH

theorem pg_prime_of_theta_lt {x y : ℝ} (h : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  by_contra hno
  push Not at hno
  have hsub : (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨hp0, hpy⟩, hpr⟩ := hp
    have hy0 : 0 ≤ y := by
      by_contra hneg; push Not at hneg
      rw [Nat.floor_of_nonpos hneg.le] at hpy; omega
    have hpy' : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp hpy
    have hpx : (p : ℝ) ≤ x := by
      by_contra hc; push Not at hc
      exact absurd hpy' (not_le.mpr (hno p hpr hc))
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg p) hpx
    exact ⟨⟨hp0, (Nat.le_floor_iff hx0).mpr hpx⟩, hpr⟩
  have hle : Chebyshev.theta y ≤ Chebyshev.theta x := by
    unfold Chebyshev.theta
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  linarith

theorem pg_prime_of_psi {x y : ℝ} (hy : 1 ≤ y)
    (h : Chebyshev.psi x + 2 * √y * Real.log y < Chebyshev.psi y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  apply pg_prime_of_theta_lt
  have h1 := Chebyshev.psi_sub_theta_le hy
  have h2 := Chebyshev.theta_le_psi x
  linarith

theorem pg_bertrand {x : ℝ} (hx : 1 ≤ x) : ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x := by
  have hn : ⌊x⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    omega
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ hn
  refine ⟨p, hp, ?_, ?_⟩
  · exact (Nat.floor_lt (by linarith)).mp h1
  · have : (p : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast h2
    have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    linarith

/-- **The gap lemma.** If `|ψ(n) − n| ≤ A` at `n = ⌊x⌋` and `n = ⌊x + h⌋`, and `h > 1 + 2A + 2√y log y`
(`y = x + h`), there is a prime in `(x, x + h]`. -/
theorem pg_gap {x h A : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h)
    (hAx : |Chebyshev.psi ⌊x⌋₊ - ⌊x⌋₊| ≤ A) (hAy : |Chebyshev.psi ⌊x + h⌋₊ - ⌊x + h⌋₊| ≤ A)
    (hcond : 1 + 2 * A + 2 * √(x + h) * Real.log (x + h) < h) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + h := by
  apply pg_prime_of_psi (by linarith)
  rw [Chebyshev.psi_eq_psi_coe_floor x, Chebyshev.psi_eq_psi_coe_floor (x + h)]
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfy : x + h - 1 < (⌊x + h⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (x + h); linarith
  have h1 := (abs_le.mp hAx).2
  have h2 := (abs_le.mp hAy).1
  linarith

/-- `√y log y ≤ y^{1/2+ε}/ε`. -/
theorem pg_sqrt_log_le {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) :
    √y * Real.log y ≤ y ^ (1 / 2 + ε) / ε := by
  have h1 := Real.log_le_rpow_div hy hε
  rw [Real.sqrt_eq_rpow, Real.rpow_add' hy (by positivity), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end AST.LEFM.RH
