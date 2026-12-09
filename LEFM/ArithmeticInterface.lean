import AST.ZetaLadder
import AST.LadderConverse
import AST.VonKochRH
import AST.BlockBoundRH
import AST.GRHTransfer
import AST.PrimeGapsRH
import AST.Consequence7

/-!
# The arithmetic input of steps 4–7, as one hypothesis

AST.LEFM proves the analytic side of RH: the reflection (step 1), the prime-sum statistics and their
equivalence with RH (step 2), and the two-sided ladder (part of step 3). It has nothing that
*produces* a bound on `ψ` below exponent 1. In grh-compact that bound comes from steps 4–7: the slope
inequality `star_inequality` (theta lifts, heights), Fourier analysis on the Galois group, Selmer and
Iwasawa-type bounds, and Galois representations.

This file does not port steps 4–7. It names their output as a single hypothesis,
`DirichletHalfPlaneInput`, and proves every consequence AST.LEFM can draw from it. The hypothesis is
discharged, with no other change, by importing grh-compact (`Bridge/GrhCompact.lean`).

`DirichletHalfPlaneInput` is word for word the body of grh-compact's
`DirichletLNonvanishingRightOfHalf` (`src/Statements.lean`, which imports only Mathlib), so the bridge
closes it with `Iff.rfl`. This file imports only Mathlib and AST.LEFM: it builds in the AST project on
its own toolchain, and depends on no part of grh-compact.

Main results, each from `h : DirichletHalfPlaneInput`:
* `riemannHypothesis_of_input` : Mathlib's `RiemannHypothesis`
* `psiBoundEps_of_input`, `psiThetaBoundZeta_half_of_input` : `ψ(n) = n + O(n^{1/2+ε})`
* `blockBoundEps_of_input`, `FBoundEps_of_input` : the block bound, ε-form
* `psiChiBoundEps_of_input`, `grhChi_of_input` : the twisted bound and GRH, every `χ ≠ 1`
* `prime_gap_of_input`, `nextPrime_of_input` : consequences 2 and 7 without RH as a hypothesis

It does not import `AST.GRHTheta`: the AST notebooks record that a module importing it crashes Lean.
The twisted results go through `LadderConverse` and `GRHTransfer` instead.
-/

namespace AST.LEFM.RH

/-- **The output of steps 4–7, at the level of L-functions.** For every modulus `N ≥ 1` and every
Dirichlet character `χ` mod `N`, `L(s, χ) ≠ 0` when `Re s > 1/2`, the pole `s = 1` of the principal
character excepted. The body is that of grh-compact's `DirichletLNonvanishingRightOfHalf`, unchanged. -/
def DirichletHalfPlaneInput : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-! ### ζ: the modulus 1 -/

/-- The input at `N = 1`, where `L(s, 1) = ζ(s)`, is the bottom rung of the ζ ladder. At `s = 1`,
Mathlib's `ζ(1)` is not zero. -/
theorem zetaZeroFreeRight_half_of_input (h : DirichletHalfPlaneInput) :
    ZetaZeroFreeRight (1 / 2) := by
  intro s hs
  by_cases h1 : s = 1
  · subst h1
    exact riemannZeta_ne_zero_of_one_le_re (by simp)
  · have hL := h 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr h1)
    rwa [DirichletCharacter.LFunction_modOne_eq] at hL

/-- Mathlib's `RiemannHypothesis`, through the tail reformulation (`ZetaLadder`). -/
theorem riemannHypothesis_of_input (h : DirichletHalfPlaneInput) : RiemannHypothesis :=
  riemannHypothesis_iff_zetaZeroFreeRight_half.mpr (zetaZeroFreeRight_half_of_input h)

/-- The bottom rung of the ladder for ζ: `|ψ(n) − n| ≤ C n^{1/2+ε}` for every `ε > 0`. -/
theorem psiThetaBoundZeta_half_of_input (h : DirichletHalfPlaneInput) :
    PsiThetaBoundZeta (1 / 2) :=
  (zetaLadder_iff (1 / 2) le_rfl (by norm_num)).mpr (zetaZeroFreeRight_half_of_input h)

/-- von Koch's bound, `ψ(n) = n + O(n^{1/2+ε})` (`VonKochRH`). -/
theorem psiBoundEps_of_input (h : DirichletHalfPlaneInput) : PsiBoundEps :=
  psiBoundEps_of_RH (riemannHypothesis_of_input h)

/-- The block bound, ε-form: `|D(a, b]| ≤ C_ε b^ε` for every block with `b ≤ 2a` (`BlockBoundRH`). -/
theorem blockBoundEps_of_input (h : DirichletHalfPlaneInput) : BlockBoundEps :=
  blockBoundEps_of_RH (riemannHypothesis_of_input h)

/-- `F(n) = O(n^ε)` for every `ε > 0`. -/
theorem FBoundEps_of_input (h : DirichletHalfPlaneInput) : FBoundEps :=
  riemannHypothesis_iff_FBoundEps.mp (riemannHypothesis_of_input h)

/-! ### Dirichlet L-functions, `χ ≠ 1` -/

/-- The zero-free half-plane `Re s > 1/2` for one non-principal character. -/
theorem lFunction_zeroFreeRight_half_of_input (h : DirichletHalfPlaneInput) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 :=
  fun s hs => h N χ s hs (Or.inl hχ)

/-- The rung `θ = 1/2` for `χ`: `‖ψ(n, χ)‖ ≤ C n^{1/2+ε}` (`LadderConverse.rung_of_zeroFree`). -/
theorem psiChiBoundEps_of_input (h : DirichletHalfPlaneInput) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : PsiChiBoundEps χ :=
  rung_of_zeroFree χ hχ (1 / 2) le_rfl (by norm_num)
    (lFunction_zeroFreeRight_half_of_input h χ hχ)

/-- GRH for `χ`, on both sides of the line: every zero with `Re s > 0` has `Re s = 1/2`. -/
theorem grhChi_of_input (h : DirichletHalfPlaneInput) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : GRHChi χ :=
  grhChi_of_psiChiBoundEps_any χ hχ (psiChiBoundEps_of_input h χ hχ)

/-! ### Consequences 2 and 7 -/

/-- A prime in every interval `(x, x + K x^{1/2+ε}]` (consequence 2). -/
theorem prime_gap_of_input (h : DirichletHalfPlaneInput) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + K * x ^ (1 / 2 + ε) :=
  rh_prime_gap (riemannHypothesis_of_input h)

/-- The next prime after `n` is at most `n + K n^{1/2+ε}` (consequence 7). -/
theorem nextPrime_of_input (h : DirichletHalfPlaneInput) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
      (nextPrime n : ℝ) ≤ n + K * (n : ℝ) ^ (1 / 2 + ε) :=
  rh_nextPrime_le (riemannHypothesis_of_input h)

end AST.LEFM.RH
