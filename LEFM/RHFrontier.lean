import AST.RHTail

/-!
# AST.LEFM — the RH frontier

1. The 3-4-1 inequality `3 + 4 cos θ + cos 2θ ≥ 0`, the trigonometric core of
   de la Vallée Poussin's zero-free region.
2. The tail `ζ / E_LEFM` has no zeros on the half-plane `1 ≤ Re s`.
3. `RHUpTo T`: the exact statement a finite verification to height `T` proves,
   and `RiemannHypothesis ↔ ∀ T, RHUpTo T`.
-/

namespace AST.LEFM.RH

/-- `3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)²`. -/
theorem three_four_one_eq (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]
  ring

/-- The 3-4-1 inequality. -/
theorem three_four_one (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [three_four_one_eq]
  positivity

/-- The tail has no zeros on `1 ≤ Re s`. -/
theorem tail_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaTail s ≠ 0 := by
  have hE : E_LEFM s ≠ 0 := E_LEFM_ne_zero_of_re_pos (by linarith)
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
  unfold zetaTail
  exact div_ne_zero hz hE

/-- What a verification of the zeros up to height `T` establishes. -/
def RHUpTo (T : ℝ) : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → |s.im| ≤ T → s.re = 1 / 2

/-- A verification to height `T'` covers every lower height. -/
theorem RHUpTo_mono {T T' : ℝ} (hTT : T ≤ T') (h : RHUpTo T') : RHUpTo T := by
  intro s hz hp hl him
  exact h s hz hp hl (le_trans him hTT)

/-- RH implies every finite verification. -/
theorem riemannHypothesis_imp_RHUpTo (hRH : RiemannHypothesis) (T : ℝ) : RHUpTo T := by
  intro s hz hpos hlt _
  have hOne : s ≠ 1 := by
    intro h1
    first
      | (rw [h1, Complex.one_re] at hlt; exact lt_irrefl _ hlt)
      | (subst h1; simp at hlt)
  exact hRH s hz (not_trivial_of_re_pos hpos) hOne

/-- RH is exactly "verified to every height". -/
theorem riemannHypothesis_iff_forall_RHUpTo : RiemannHypothesis ↔ ∀ T : ℝ, RHUpTo T := by
  constructor
  · intro hRH T
    exact riemannHypothesis_imp_RHUpTo hRH T
  · intro hAll s hz hNotTriv _hOne
    obtain ⟨hpos, hlt⟩ := nontrivial_zero_mem_critical_strip hz hNotTriv
    exact hAll (|s.im|) s hz hpos hlt (le_refl _)

/-- A finite verification is equally a statement about the tail. -/
theorem RHUpTo_iff_tail (T : ℝ) :
    RHUpTo T ↔ ∀ s : ℂ, zetaTail s = 0 → 0 < s.re → s.re < 1 → |s.im| ≤ T → s.re = 1 / 2 := by
  constructor
  · intro h s ht hp hl him
    exact h s ((zeta_eq_zero_iff_tail_eq_zero hp).mpr ht) hp hl him
  · intro h s hz hp hl him
    exact h s ((zeta_eq_zero_iff_tail_eq_zero hp).mp hz) hp hl him

end AST.LEFM.RH
