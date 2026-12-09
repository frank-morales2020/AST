import AST.RHZeroFree
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# AST.LEFM — RH is equivalent to the continuation of `−ζ'/ζ` (version 27)

Version 12 proved `riemannHypothesis_of_logDerivContinues`: if `−ζ'/ζ` continues analytically from `Re s > 2` to
`Re s > 1/2`, `s ≠ 1`, then RH. This file proves the converse, so that the equivalence is checked in Lean:

* `zeta_ne_zero_of_RH`: under RH, `ζ(s) ≠ 0` for `Re s > 1/2`;
* `logDerivContinues_of_RH`: under RH, `−ζ'/ζ` itself is analytic on `Re s > 1/2`, `s ≠ 1`;
* `riemannHypothesis_iff_logDerivContinues`: **RH ⟺ `LogDerivContinues`**.

The statement is Mathlib's `RiemannHypothesis`. This is a reformulation of RH, not a proof of it.
-/

namespace AST.LEFM.RH

/-- Under RH, `ζ` has no zero with `Re s > 1/2`. -/
theorem zeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  by_cases h1 : s = 1
  · rw [h1] at hz
    exact riemannZeta_one_ne_zero hz
  · have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      rw [hn] at hs
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
        first
          | simp
          | (simp; ring)
          | (rw [Complex.mul_re]; simp)
      rw [hre] at hs
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h := hRH s hz htriv h1
    linarith

theorem isOpen_hpmo : IsOpen halfPlaneMinusOne := by
  show IsOpen ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s ≠ 1})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne

/-- **RH ⟹ `−ζ'/ζ` is analytic on `Re s > 1/2`, `s ≠ 1`.** -/
theorem logDerivContinues_of_RH (hRH : RiemannHypothesis) : LogDerivContinues := by
  refine ⟨fun s => -deriv riemannZeta s / riemannZeta s, ?_, fun s _ => rfl⟩
  have hζ : DifferentiableOn ℂ riemannZeta halfPlaneMinusOne := fun s hs =>
    (differentiableAt_riemannZeta (mem_halfPlaneMinusOne.mp hs).2).differentiableWithinAt
  have hζa : AnalyticOnNhd ℂ riemannZeta halfPlaneMinusOne := hζ.analyticOnNhd isOpen_hpmo
  apply DifferentiableOn.analyticOnNhd _ isOpen_hpmo
  intro s hs
  have hs' := mem_halfPlaneMinusOne.mp hs
  have hd : DifferentiableAt ℂ (deriv riemannZeta) s := ((hζa s hs).deriv).differentiableAt
  exact ((hd.neg).div (differentiableAt_riemannZeta hs'.2) (zeta_ne_zero_of_RH hRH hs'.1)).differentiableWithinAt

/-- **RH ⟺ the continuation of `−ζ'/ζ` to `Re s > 1/2`, `s ≠ 1`**, both directions in Lean. -/
theorem riemannHypothesis_iff_logDerivContinues : RiemannHypothesis ↔ LogDerivContinues :=
  ⟨logDerivContinues_of_RH, riemannHypothesis_of_logDerivContinues⟩

end AST.LEFM.RH
