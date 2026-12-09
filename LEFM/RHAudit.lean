import AST.GRHTransfer

/-!
# Statement audit for the reductions to `RiemannHypothesis` (version 19)

A formal proof is only as good as its statements. The theorems below are checked by the same kernel as the
proofs: each conclusion is Mathlib's own `RiemannHypothesis` (not a local restatement), and each hypothesis is,
by definition, the inequality printed in the paper, with Mathlib's own von Mangoldt function.
-/

namespace AST.LEFM.RH

/-- The conclusion of the reduction is Mathlib's `RiemannHypothesis`. -/
theorem audit_main_statement : (∃ C : ℝ, BlockBound C) → _root_.RiemannHypothesis :=
  riemannHypothesis_of_blockBound

/-- `BlockBound C` unfolds to the printed inequality, with Mathlib's `vonMangoldt`. -/
theorem audit_blockBound_unfolds (C : ℝ) :
    BlockBound C ↔ ∀ a b : ℕ, 2 ≤ a → a < b → b ≤ 2 * a →
      |∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n / Real.sqrt n
        - (2 * Real.sqrt b - 2 * Real.sqrt a)| ≤ C * Real.log b ^ 2 := by
  first
    | (simp only [BlockBound, blockDev, vonM_eq]; done)
    | (unfold BlockBound blockDev; simp only [vonM_eq]; done)
    | (simp [BlockBound, blockDev, vonM_eq]; done)

/-- The conclusion of the sharper reduction (V14) is Mathlib's `RiemannHypothesis`. -/
theorem audit_eps_statement : BlockBoundEps → _root_.RiemannHypothesis :=
  riemannHypothesis_of_blockBoundEps

/-- `BlockBoundEps` unfolds to the printed inequality, with Mathlib's `vonMangoldt`. -/
theorem audit_blockBoundEps_unfolds :
    BlockBoundEps ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 2 ≤ a → a < b → b ≤ 2 * a →
      |∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n / Real.sqrt n
        - (2 * Real.sqrt b - 2 * Real.sqrt a)| ≤ C * (b : ℝ) ^ ε := by
  first
    | (simp only [BlockBoundEps, BlockBoundPow, blockDev, vonM_eq]; done)
    | (unfold BlockBoundEps BlockBoundPow blockDev; simp only [vonM_eq]; done)
    | (simp [BlockBoundEps, BlockBoundPow, blockDev, vonM_eq]; done)

/-- The conclusion of `ψ(x) = x + O(x^{1/2+ε}) ⇒ RH` (V15) is Mathlib's `RiemannHypothesis`. -/
theorem audit_psi_statement : PsiBoundEps → _root_.RiemannHypothesis :=
  riemannHypothesis_of_psiBoundEps

/-- `PsiBoundEps` unfolds to the printed inequality, with Mathlib's `vonMangoldt`. -/
theorem audit_psiBoundEps_unfolds :
    PsiBoundEps ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k - (n : ℝ)|
        ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  first
    | (simp only [PsiBoundEps, psiN, vonM_eq]; done)
    | (unfold PsiBoundEps psiN; simp only [vonM_eq]; done)
    | (simp [PsiBoundEps, psiN, vonM_eq]; done)

/-- The conclusion of the reduction for `L(s, χ)` (V16) is Mathlib's own `DirichletCharacter.LFunction`. -/
theorem audit_grh_statement {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    PsiChiBoundEps χ → ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 :=
  grhRight_of_psiChiBoundEps χ hχ

/-- `PsiChiBoundEps χ` unfolds to the printed inequality, with Mathlib's `vonMangoldt`. -/
theorem audit_psiChiBoundEps_unfolds {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    PsiChiBoundEps χ ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖∑ k ∈ Finset.Icc 1 n, χ k * ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖
        ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  first
    | exact Iff.rfl
    | (simp only [PsiChiBoundEps, psiChi, chiLam]; done)
    | (unfold PsiChiBoundEps psiChi chiLam; exact Iff.rfl)

/-- GRH for a primitive character (V17): the conclusion is stated with Mathlib's own
`DirichletCharacter.LFunction` and `DirichletCharacter.IsPrimitive`, on both sides of the critical line. -/
theorem audit_grh_full_statement {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (h1 : χ ≠ 1) :
    PsiChiBoundEps χ → ∀ s : ℂ, 0 < s.re → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  grhChi_of_psiChiBoundEps hχ h1

/-- GRH for every Dirichlet character `χ ≠ 1` (V18), primitive or not: the conclusion is stated with Mathlib's own
`DirichletCharacter.LFunction`, the hypothesis with Mathlib's `primitiveCharacter`. -/
theorem audit_grh_all_statement {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h1 : χ ≠ 1) :
    PsiChiBoundEps χ.primitiveCharacter →
      ∀ s : ℂ, 0 < s.re → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  grhChi_all_of_psiChiBoundEps χ h1

/-- GRH for every Dirichlet character `χ ≠ 1` from the bound for `χ` itself (V19), stated with Mathlib's own
`DirichletCharacter.LFunction`. -/
theorem audit_grh_any_statement {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h1 : χ ≠ 1) :
    PsiChiBoundEps χ → ∀ s : ℂ, 0 < s.re → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  grhChi_of_psiChiBoundEps_any χ h1

/-- The twisted block hypothesis (V19) is the printed inequality on blocks `1 ≤ a < b ≤ 2a`. -/
theorem audit_twistBlockBoundEps_unfolds {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    TwistBlockBoundEps χ ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 2 * a →
      ‖∑ k ∈ Finset.Icc 1 b, χ k * ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) / ((Real.sqrt k : ℝ) : ℂ)
        - ∑ k ∈ Finset.Icc 1 a, χ k * ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) / ((Real.sqrt k : ℝ) : ℂ)‖
        ≤ C * (b : ℝ) ^ ε := by
  first
    | exact Iff.rfl
    | (simp only [TwistBlockBoundEps, sumChi, coeffChi, chiLam]; done)
    | (unfold TwistBlockBoundEps sumChi coeffChi chiLam; exact Iff.rfl)

end AST.LEFM.RH
