import AST.GRHPartialSum
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# AST.LEFM — GRH for a primitive character, both sides of the line (version 17)

V16 proved, for every Dirichlet character `χ ≠ 1`, that `ψ(x, χ) = O(x^{1/2+ε})` for every `ε > 0` implies
`L(s, χ) ≠ 0` for `Re s > 1/2` (`grhRight_of_psiChiBoundEps`). This file adds the other half.

* `χ⁻¹ = conj χ` for complex characters and `Λ` is real, so `ψ(x, χ⁻¹) = conj ψ(x, χ)`: the hypothesis for `χ`
  gives the same hypothesis for `χ⁻¹` (`psiChiBoundEps_inv`).
* For `Re s > 0` the Gamma factor does not vanish, so a zero of `L(s, χ)` is a zero of the completed
  L-function `Λ(s, χ)` (`completedLFunction_eq_zero_of_LFunction`).
* Mathlib's functional equation for primitive characters, applied to `χ⁻¹` (also primitive), gives
  `Λ(1 − s, χ⁻¹) = N^{s − 1/2} ε(χ⁻¹) Λ(s, χ)`, so `L(1 − s, χ⁻¹) = 0` (`LFunction_inv_one_sub_eq_zero`).
  No property of the root number is needed.
* A zero with `0 < Re s < 1/2` would give a zero of `L(·, χ⁻¹)` with real part `> 1/2`.

Result (`grhChi_of_psiChiBoundEps`): for every primitive `χ ≠ 1`, if `ψ(x, χ) = O(x^{1/2+ε})` for every `ε > 0`,
then every zero of `L(s, χ)` with `Re s > 0` has `Re s = 1/2`. The zeros with `Re s ≤ 0` are the trivial
zeros of the Gamma factor. This is GRH for `χ`, conditional on one bound on twisted prime sums.
-/

namespace AST.LEFM.RH

open Complex

variable {N : ℕ} [NeZero N]

/-- **GRH for `χ`**: every zero of `L(s, χ)` with `Re s > 0` lies on `Re s = 1/2`. -/
def GRHChi (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 0 < s.re → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem chiLam_inv (χ : DirichletCharacter ℂ N) (n : ℕ) :
    chiLam χ⁻¹ n = (starRingEnd ℂ) (chiLam χ n) := by
  have h : χ⁻¹ (n : ZMod N) = (starRingEnd ℂ) (χ (n : ZMod N)) := by
    first
      | exact (MulChar.star_apply' χ _).symm
      | (rw [← MulChar.star_apply']; rfl)
  simp only [chiLam]
  rw [h, map_mul, Complex.conj_ofReal]

theorem psiChi_inv (χ : DirichletCharacter ℂ N) (n : ℕ) :
    psiChi χ⁻¹ n = (starRingEnd ℂ) (psiChi χ n) := by
  simp only [psiChi, map_sum, chiLam_inv]

theorem sumChi_inv (χ : DirichletCharacter ℂ N) (n : ℕ) :
    sumChi χ⁻¹ n = (starRingEnd ℂ) (sumChi χ n) := by
  simp only [sumChi, coeffChi, map_sum, map_div₀, chiLam_inv, Complex.conj_ofReal]

theorem psiChiBoundEps_inv (χ : DirichletCharacter ℂ N) (h : PsiChiBoundEps χ) : PsiChiBoundEps χ⁻¹ := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, fun n hn => by rw [psiChi_inv, Complex.norm_conj]; exact hC n hn⟩

theorem twistFBoundEps_inv (χ : DirichletCharacter ℂ N) (h : TwistFBoundEps χ) : TwistFBoundEps χ⁻¹ := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, fun n hn => by rw [sumChi_inv, Complex.norm_conj]; exact hC n hn⟩

theorem gammaFactor_ne_zero (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hχ.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    rw [add_re, one_re]
    linarith

theorem completedLFunction_eq_zero_of_LFunction (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re)
    (h : DirichletCharacter.LFunction χ s = 0) : DirichletCharacter.completedLFunction χ s = 0 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
  rw [h, eq_comm, div_eq_zero_iff] at hL
  exact hL.resolve_right (gammaFactor_ne_zero χ hs)

theorem LFunction_eq_zero_of_completed (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 0)
    (h : DirichletCharacter.completedLFunction χ s = 0) : DirichletCharacter.LFunction χ s = 0 := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs), h, zero_div]

/-- The functional equation moves a zero at `s` (`Re s > 0`, `s ≠ 1`) to a zero of `L(·, χ⁻¹)` at `1 − s`. -/
theorem LFunction_inv_one_sub_eq_zero {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) (h : DirichletCharacter.LFunction χ s = 0) :
    DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0 := by
  have hc := completedLFunction_eq_zero_of_LFunction χ hs h
  have hfe := hχ.inv.completedLFunction_one_sub s
  rw [inv_inv, hc, mul_zero] at hfe
  exact LFunction_eq_zero_of_completed χ⁻¹ (sub_ne_zero.mpr (Ne.symm hs1)) hfe

/-- **Both halves**: `GRHRight χ` and `GRHRight χ⁻¹` give GRH for a primitive `χ`. -/
theorem grhChi_of_grhRight {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hR : GRHRight χ)
    (hRinv : GRHRight χ⁻¹) : GRHChi χ := by
  intro s hs hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs1 : s ≠ 1 := by
      rintro rfl
      rw [one_re] at hlt
      linarith
    have h' := LFunction_inv_one_sub_eq_zero hχ hs hs1 hz
    exact hRinv (1 - s) (by rw [sub_re, one_re]; linarith) h'
  · exact hR s hgt hz

/-- **GRH for a primitive `χ ≠ 1` from one bound on twisted prime sums**, machine-checked:
if `ψ(x, χ) = O(x^{1/2+ε})` for every `ε > 0`, every zero of `L(s, χ)` with `Re s > 0` has `Re s = 1/2`. -/
theorem grhChi_of_psiChiBoundEps {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (h1 : χ ≠ 1)
    (hψ : PsiChiBoundEps χ) : GRHChi χ :=
  grhChi_of_grhRight hχ (grhRight_of_psiChiBoundEps χ h1 hψ)
    (grhRight_of_psiChiBoundEps χ⁻¹ (inv_ne_one.mpr h1) (psiChiBoundEps_inv χ hψ))

/-- The same from `F_χ(n) = Σ_{k ≤ n} χ(k) Λ(k)/√k = O(n^ε)` for every `ε > 0`. -/
theorem grhChi_of_twistFBoundEps {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (h1 : χ ≠ 1)
    (hF : TwistFBoundEps χ) : GRHChi χ :=
  grhChi_of_grhRight hχ (grhRight_of_twistFBoundEps χ h1 hF)
    (grhRight_of_twistFBoundEps χ⁻¹ (inv_ne_one.mpr h1) (twistFBoundEps_inv χ hF))

end AST.LEFM.RH
