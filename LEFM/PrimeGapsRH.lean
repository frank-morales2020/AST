import AST.ZetaLadder
import AST.PsiPNTBridge
import AST.PrimeGapCore

/-!
# AST.LEFM — Consequence 2 under RH: prime gaps `p_{n+1} − p_n = O(p_n^{1/2+ε})`

From `riemannHypothesis_iff_psiThetaBoundZeta_half` (Stage 1), `|ψ(n) − n| ≤ C n^{1/2+ε}`; the gap lemma
(`PrimeGapCore`) then puts a prime in every interval `(x, x + K x^{1/2+ε}]`.
-/

open Real

namespace AST.LEFM.RH

theorem pg_cheb_eq_psiN (n : ℕ) : Chebyshev.psi n = psiN n := by
  unfold Chebyshev.psi psiN
  rw [Nat.floor_natCast]
  have hset : Finset.Ioc 0 n = Finset.Icc 1 n := by ext k; simp; omega
  rw [hset]
  exact Finset.sum_congr rfl fun k _ => (vonM_eq_vonMangoldt k).symm

/-- **Consequence 2 (RH ⟹ prime gaps).** Under RH, for every `ε > 0` there is `K` with a prime in every
interval `(x, x + K x^{1/2+ε}]`, `x ≥ 1`. -/
theorem rh_prime_gap (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + K * x ^ (1 / 2 + ε) := by
  intro ε hε
  set e : ℝ := min ε (1 / 4) with hedef
  have he0 : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he4 : e ≤ 1 / 4 := min_le_right _ _
  obtain ⟨C, hC⟩ := (riemannHypothesis_iff_psiThetaBoundZeta_half.mp hRH) e he0
  set a : ℝ := 1 / 2 + e with hadef
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by linarith
  set C' : ℝ := |C|
  have hC'0 : 0 ≤ C' := abs_nonneg _
  set K : ℝ := 4 * C' + 4 / e + 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hxa1 : 1 ≤ x ^ a := Real.one_le_rpow hx ha0
  have hxaε : x ^ a ≤ x ^ (1 / 2 + ε) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  suffices H : ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + K * x ^ a by
    obtain ⟨p, hp, h1, h2⟩ := H
    exact ⟨p, hp, h1, h2.trans (by gcongr)⟩
  by_cases hcase : x ≤ K * x ^ a
  · obtain ⟨p, hp, h1, h2⟩ := pg_bertrand hx
    exact ⟨p, hp, h1, by linarith⟩
  push Not at hcase
  set h : ℝ := K * x ^ a with hhdef
  have hh0 : 0 ≤ h := by positivity
  set y : ℝ := x + h with hydef
  have hy2 : y ≤ 2 * x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hya : y ^ a ≤ 2 * x ^ a := by
    calc y ^ a ≤ (2 * x) ^ a := Real.rpow_le_rpow hy0 hy2 ha0
      _ = (2 : ℝ) ^ a * x ^ a := Real.mul_rpow (by norm_num) hx0
      _ ≤ 2 * x ^ a := by
          gcongr
          calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
            _ = 2 := Real.rpow_one 2
  have hbound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y → |Chebyshev.psi n - n| ≤ C' * (2 * x ^ a) := by
    intro n hn hny
    rw [pg_cheb_eq_psiN]
    calc |psiN n - n| ≤ C * (n : ℝ) ^ (1 / 2 + e) := hC n hn
      _ ≤ C' * (n : ℝ) ^ a := by gcongr; exact le_abs_self C
      _ ≤ C' * y ^ a := by gcongr
      _ ≤ C' * (2 * x ^ a) := by gcongr
  have hfx1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfy1 : 1 ≤ ⌊y⌋₊ := le_trans hfx1 (Nat.floor_le_floor (by linarith))
  have hAx := hbound ⌊x⌋₊ hfx1 (le_trans (Nat.floor_le hx0) (by linarith))
  have hAy := hbound ⌊y⌋₊ hfy1 (Nat.floor_le hy0)
  have hlog : √y * Real.log y ≤ 2 * x ^ a / e := by
    calc √y * Real.log y ≤ y ^ (1 / 2 + e) / e := pg_sqrt_log_le hy0 he0
      _ ≤ 2 * x ^ a / e := by gcongr
  have hcond : 1 + 2 * (C' * (2 * x ^ a)) + 2 * √y * Real.log y < h := by
    have e1 : 2 * (2 * x ^ a / e) = 4 / e * x ^ a := by ring
    have e2 : h = 4 * C' * x ^ a + 4 / e * x ^ a + 2 * x ^ a := by rw [hhdef, hK]; ring
    nlinarith
  exact pg_gap hx hh0 hAx hAy hcond

/-- Consecutive primes: under RH, the next prime after `p` is at most `p + K p^{1/2+ε}`. -/
theorem rh_prime_gap_consecutive (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ p : ℕ, p.Prime →
      ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) ≤ p + K * (p : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨K, hK⟩ := rh_prime_gap hRH ε hε
  refine ⟨K, fun p hp => ?_⟩
  obtain ⟨q, hq, h1, h2⟩ := hK p (by exact_mod_cast hp.one_lt.le)
  exact ⟨q, hq, by exact_mod_cast h1, h2⟩

end AST.LEFM.RH
