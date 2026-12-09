import AST.RHTail

/-!
# AST.LEFM — Connes' cutoff 13

Connes, Consani and Moscovici (2025) build self-adjoint operators from the Weil
quadratic form restricted to the primes `p ≤ c`; at `c = 13` their spectra
approximate the first fifty zeros of ζ. This file records that their prime set
at `c = 13` is exactly the AST.LEFM kernel `R`, so the cutoff-13 Euler product is
`E_LEFM`. The reality of their approximate zeros and their convergence are NOT
formalized here.
-/

namespace AST.LEFM.RH

/-- Connes' cutoff 13 selects exactly the kernel `R = {2, 3, 5, 7, 11, 13}`. -/
theorem connes_cutoff_primes : primesUpTo 13 = R := by
  first
    | decide
    | (refine Finset.Subset.antisymm ?_ R_subset_primesUpTo_13
       intro p hp
       have hPrime : Nat.Prime p := mem_primesUpTo_prime hp
       obtain ⟨h2, h13⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
       interval_cases p <;> first | decide | (exfalso; revert hPrime; decide))

/-- The Euler product at Connes' cutoff 13 is the AST.LEFM operator. -/
theorem E_LEFM_on_connes_cutoff (s : ℂ) : E_LEFM_on (primesUpTo 13) s = E_LEFM s :=
  (congrArg (fun S => E_LEFM_on S s) connes_cutoff_primes).trans (E_LEFM_on_R_eq s)

/-- Each prime-power weight `log p · p^(-k/2)` of the Weil form is positive. -/
theorem weil_prime_weight_pos {p : ℕ} (hp : Nat.Prime p) (k : ℝ) :
    0 < Real.log (p : ℝ) * (p : ℝ) ^ (-k / 2) := by
  have h1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  exact mul_pos (Real.log_pos h1) (Real.rpow_pos_of_pos (by linarith) _)

end AST.LEFM.RH
