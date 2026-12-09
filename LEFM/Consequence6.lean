import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# AST.LEFM — Consequence 6: the Hilbert–Pólya criterion

* `hilbertPolya_implies_RH`: if the ordinates `(ρ − 1/2)/i` of all nontrivial zeros are eigenvalues of one
  symmetric (self-adjoint) operator on a complex inner-product space, then RH holds (eigenvalues of a symmetric
  operator are real).
* `rh_iff_ordinates_real`: RH ⟺ every ordinate `(ρ − 1/2)/i` is real — the spectral form of RH.
The existence of such an operator (Hilbert–Pólya) is open; GUE statistics are observed, not proved.
-/

open Complex

namespace AST.LEFM.RH

/-- The ordinate of `ρ`: `(ρ − 1/2)/i`, real exactly when `Re ρ = 1/2`. -/
noncomputable def ordinate (ρ : ℂ) : ℂ := (ρ - 1 / 2) / I

theorem ordinate_im (ρ : ℂ) : (ordinate ρ).im = 1 / 2 - ρ.re := by
  unfold ordinate
  rw [Complex.div_I]
  simp

theorem ordinate_real_iff (ρ : ℂ) : (starRingEnd ℂ) (ordinate ρ) = ordinate ρ ↔ ρ.re = 1 / 2 := by
  rw [Complex.conj_eq_iff_im, ordinate_im]
  constructor <;> intro h <;> linarith

/-- The Hilbert–Pólya hypothesis. -/
def HilbertPolya : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (T : E →ₗ[ℂ] E), T.IsSymmetric ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) → ρ ≠ 1 →
      Module.End.HasEigenvalue T (ordinate ρ)

/-- **Consequence 6.** Hilbert–Pólya ⟹ RH. -/
theorem hilbertPolya_implies_RH (h : HilbertPolya) : RiemannHypothesis := by
  obtain ⟨E, _, _, T, hT, hev⟩ := h
  intro ρ hz htriv hne
  exact (ordinate_real_iff ρ).mp (hT.conj_eigenvalue_eq_self (hev ρ hz htriv hne))

/-- RH in spectral form: every nontrivial zero has a real ordinate. -/
theorem rh_iff_ordinates_real : RiemannHypothesis ↔
    ∀ ρ : ℂ, riemannZeta ρ = 0 → (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) → ρ ≠ 1 →
      (starRingEnd ℂ) (ordinate ρ) = ordinate ρ := by
  constructor
  · intro hRH ρ hz htriv hne
    exact (ordinate_real_iff ρ).mpr (hRH ρ hz htriv hne)
  · intro h ρ hz htriv hne
    exact (ordinate_real_iff ρ).mp (h ρ hz htriv hne)

end AST.LEFM.RH
