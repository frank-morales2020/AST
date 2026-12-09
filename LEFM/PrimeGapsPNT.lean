import AST.PNTError
import AST.PrimeGapCore

/-!
# AST.LEFM — Consequence 2 unconditionally: prime gaps `O(p e^{−c√log p})`

From `pnt_error` (Stage 2b), `|ψ(n) − n| ≤ C n e^{−c√log n}`; the gap lemma puts a prime in every interval
`(x, x + K x e^{−c√log x}]`.
-/

open Real

namespace AST.LEFM.RH

theorem pg_cheb_eq_psiPNT (n : ℕ) : Chebyshev.psi n = psiPNT n := by
  unfold Chebyshev.psi psiPNT
  rw [Nat.floor_natCast]
  have hset : Finset.Ioc 0 n = Finset.Icc 1 n := by ext k; simp; omega
  rw [hset]

set_option maxHeartbeats 1600000 in
/-- **Consequence 2, unconditional.** There are `c > 0` and `K` with a prime in every interval
`(x, x + K x e^{−c√log x}]`, `x ≥ 1`. -/
theorem pnt_prime_gap : ∃ c K : ℝ, 0 < c ∧ ∀ x : ℝ, 1 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + K * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, C, hc, hC⟩ := pnt_error
  set c₀ : ℝ := min c 1 with hc₀
  have hc₀0 : 0 < c₀ := lt_min hc one_pos
  have hc₀c : c₀ ≤ c := min_le_left _ _
  have hc₀1 : c₀ ≤ 1 := min_le_right _ _
  set C' : ℝ := |C|
  have hC'0 : 0 ≤ C' := abs_nonneg _
  set K : ℝ := 2 + 4 * C' * Real.exp c₀ + 16 * Real.exp (c₀ ^ 2) + Real.exp (c₀ * √(Real.log 3)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨c₀, K, hc₀0, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hx
  set E : ℝ := Real.exp (-c₀ * √L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set h : ℝ := K * x * E with hhdef
  have hh0 : 0 ≤ h := by positivity
  by_cases hcase : x ≤ h
  · obtain ⟨p, hp, h1, h2⟩ := pg_bertrand hx
    exact ⟨p, hp, h1, by linarith⟩
  push Not at hcase
  have hx3 : 3 ≤ x := by
    by_contra hlt; push Not at hlt
    have hlog : L ≤ Real.log 3 := Real.log_le_log hx0 hlt.le
    have hKE : 1 ≤ K * E := by
      have h1 : Real.exp (c₀ * √(Real.log 3)) * E ≥ 1 := by
        rw [hE, ← Real.exp_add]
        apply Real.one_le_exp
        have : √L ≤ √(Real.log 3) := Real.sqrt_le_sqrt hlog
        nlinarith
      have h2 : Real.exp (c₀ * √(Real.log 3)) ≤ K := by
        rw [hK]; have := Real.exp_pos c₀; have := Real.exp_pos (c₀ ^ 2); nlinarith
      nlinarith
    have : x ≤ h := by rw [hhdef]; nlinarith
    linarith
  have hL1 : 1 ≤ L := pe_one_le_log hx3
  have hsL : 1 ≤ √L := pe_one_le_sqrt hL1
  have hsL2 : √L ^ 2 = L := Real.sq_sqrt hL0
  set y : ℝ := x + h with hydef
  have hy2 : y ≤ 2 * x := by linarith
  have hy0 : 0 < y := by linarith
  -- `1 ≤ x E`
  have hxE : 1 ≤ x * E := by
    rw [hE, hL] at *
    have : x * Real.exp (-c₀ * √(Real.log x)) = Real.exp (Real.log x - c₀ * √(Real.log x)) := by
      rw [Real.exp_sub, Real.exp_log hx0, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
    rw [this]; apply Real.one_le_exp; nlinarith
  -- the bound on `|ψ(n) − n|` at `⌊x⌋`, `⌊y⌋`
  have hbound : ∀ n : ℕ, x / 2 ≤ n → (n : ℝ) ≤ 2 * x →
      |Chebyshev.psi n - n| ≤ 2 * C' * Real.exp c₀ * (x * E) := by
    intro n hn1 hn2
    have hn3 : (1 : ℝ) < n := by linarith
    have hn' : 1 < n := by exact_mod_cast hn3
    have hn : 2 ≤ n := hn'
    rw [pg_cheb_eq_psiPNT]
    have hsh := pe_sqrt_log_shift hx3 hn1
    have hexp : Real.exp (-c * √(Real.log n)) ≤ Real.exp c₀ * E := by
      rw [hE, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : 0 ≤ √(Real.log n) := Real.sqrt_nonneg _
      nlinarith
    calc |psiPNT n - n| ≤ C * n * Real.exp (-c * √(Real.log n)) := hC n hn
      _ ≤ C' * n * Real.exp (-c * √(Real.log n)) := by gcongr; exact le_abs_self C
      _ ≤ C' * (2 * x) * (Real.exp c₀ * E) := by gcongr
      _ = 2 * C' * Real.exp c₀ * (x * E) := by ring
  have hfx : x / 2 ≤ (⌊x⌋₊ : ℝ) := by have := Nat.lt_floor_add_one x; linarith
  have hfx' : (⌊x⌋₊ : ℝ) ≤ 2 * x := by have := Nat.floor_le hx0.le; linarith
  have hfy : x / 2 ≤ (⌊y⌋₊ : ℝ) := by
    have : (⌊x⌋₊ : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.floor_le_floor (by linarith)
    linarith
  have hfy' : (⌊y⌋₊ : ℝ) ≤ 2 * x := (Nat.floor_le hy0.le).trans hy2
  have hAx := hbound ⌊x⌋₊ hfx hfx'
  have hAy := hbound ⌊y⌋₊ hfy hfy'
  -- `√y log y ≤ 8 e^{c₀²} x E`
  have hsq : √y * Real.log y ≤ 8 * Real.exp (c₀ ^ 2) * (x * E) := by
    have h1 : √y ≤ 2 * Real.exp (L / 2) := by
      have : √x = Real.exp (L / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, hL]; ring_nf
      calc √y ≤ √(2 * x) := Real.sqrt_le_sqrt hy2
        _ = √2 * √x := Real.sqrt_mul (by norm_num) x
        _ ≤ 2 * √x := by
            gcongr
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
        _ = 2 * Real.exp (L / 2) := by rw [this]
    have h2 : Real.log y ≤ L + 1 := by
      calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log hy0 hy2
        _ = Real.log 2 + L := Real.log_mul (by norm_num) hx0.ne'
        _ ≤ L + 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : L + 1 ≤ 4 * Real.exp (L / 4) := by have := Real.add_one_le_exp (L / 4); linarith
    have h4 : c₀ * √L ≤ L / 4 + c₀ ^ 2 := by nlinarith [sq_nonneg (√L / 2 - c₀)]
    have hxE' : x * E = Real.exp (L - c₀ * √L) := by
      rw [hE, Real.exp_sub, hL, Real.exp_log hx0, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
    have h5 : Real.exp (3 * L / 4) ≤ Real.exp (c₀ ^ 2) * (x * E) := by
      rw [hxE', ← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    calc √y * Real.log y ≤ (2 * Real.exp (L / 2)) * (4 * Real.exp (L / 4)) :=
          mul_le_mul h1 (h2.trans h3) hlogy (by positivity)
      _ = 8 * Real.exp (3 * L / 4) := by
          rw [show (2 * Real.exp (L / 2)) * (4 * Real.exp (L / 4)) = 8 * (Real.exp (L / 2) * Real.exp (L / 4))
            by ring, ← Real.exp_add]; ring_nf
      _ ≤ 8 * (Real.exp (c₀ ^ 2) * (x * E)) := by gcongr
      _ = _ := by ring
  have hcond : 1 + 2 * (2 * C' * Real.exp c₀ * (x * E)) + 2 * √y * Real.log y < h := by
    have hxE0 : 0 < x * E := by positivity
    have e1 : h = (2 + 4 * C' * Real.exp c₀ + 16 * Real.exp (c₀ ^ 2) + Real.exp (c₀ * √(Real.log 3))) * (x * E) := by
      rw [hhdef, hK]; ring
    have hpos : 0 < Real.exp (c₀ * √(Real.log 3)) * (x * E) := by positivity
    nlinarith
  obtain ⟨p, hp, h1, h2⟩ := pg_gap hx hh0 hAx hAy hcond
  exact ⟨p, hp, h1, by rw [hhdef] at h2; linarith⟩

/-- Consecutive primes, unconditionally: the next prime after `p` is at most `p + K p e^{−c√log p}`. -/
theorem pnt_prime_gap_consecutive : ∃ c K : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) ≤ p + K * p * Real.exp (-c * Real.sqrt (Real.log p)) := by
  obtain ⟨c, K, hc, hK⟩ := pnt_prime_gap
  refine ⟨c, K, hc, fun p hp => ?_⟩
  obtain ⟨q, hq, h1, h2⟩ := hK p (by exact_mod_cast hp.one_lt.le)
  exact ⟨q, hq, by exact_mod_cast h1, h2⟩

end AST.LEFM.RH
