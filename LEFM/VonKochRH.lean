import AST.PsiVonKoch
import AST.LogDerivRH
import AST.PsiPNTBridge

/-!
# AST.LEFM — RH ⟺ `ψ(x) = x + O(x^{1/2+ε})` (version 29)

Steps 1–2 (`LogDerivRH`, V27–V28) give the hypotheses of `vk_psi_bound` (`PsiVonKoch`, steps 3–4) under RH, so
RH ⟹ `PsiBoundEps`. With `riemannHypothesis_of_psiBoundEps` (V15) this is an equivalence. It is a reformulation of
RH; neither side is proved.
-/

namespace AST.LEFM.RH

/-- **RH ⟹ `ψ(n) = n + O(n^{1/2+ε})`**, for Mathlib's von Mangoldt function. -/
theorem psiPNT_bound_of_RH (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |psiPNT n - (n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  vk_psi_bound (fun _ hs => zeta_ne_zero_of_RH hRH hs) (logDerivSmall_of_RH hRH)

/-- **RH ⟹ `PsiBoundEps`.** -/
theorem psiBoundEps_of_RH (hRH : RiemannHypothesis) : PsiBoundEps := by
  intro ε hε
  obtain ⟨C, hC⟩ := psiPNT_bound_of_RH hRH ε hε
  exact ⟨C, fun n hn => by rw [psiN_eq_psiPNT]; exact hC n hn⟩

/-- **RH ⟺ `ψ(n) = n + O(n^{1/2+ε})` for every `ε > 0`**, both directions in Lean. -/
theorem riemannHypothesis_iff_psiBoundEps : RiemannHypothesis ↔ PsiBoundEps :=
  ⟨psiBoundEps_of_RH, riemannHypothesis_of_psiBoundEps⟩

end AST.LEFM.RH
