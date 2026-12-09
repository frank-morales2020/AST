import AST.GRHFunctional
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# AST.LEFM — GRH for every Dirichlet character `χ ≠ 1` (version 18)

V17 proved GRH for a primitive `χ ≠ 1` from `ψ(x, χ) = O(x^{1/2+ε})` (`grhChi_of_psiChiBoundEps`). Every
character `χ` mod `N` is induced from its primitive character `χ*` mod the conductor, and Mathlib gives
(`DirichletCharacter.LFunction_changeLevel`)

  `L(s, χ) = L(s, χ*) · ∏_{p ∣ N} (1 − χ*(p) p^{−s})`.

For `Re s > 0` no Euler factor vanishes, because `‖χ*(p) p^{−s}‖ ≤ p^{−Re s} < 1` (`eulerFactor_ne_zero`).
So the zeros of `L(s, χ)` with `Re s > 0` are those of `L(s, χ*)`, and GRH for `χ*` is GRH for `χ`
(`grhChi_of_primitive`). Result (`grhChi_all_of_psiChiBoundEps`): for every Dirichlet character `χ ≠ 1`,
if `ψ(x, χ*) = O(x^{1/2+ε})` for every `ε > 0`, every zero of `L(s, χ)` with `Re s > 0` has `Re s = 1/2`.
The zeros of an imprimitive `L(s, χ)` on `Re s = 0` come from the Euler factors and are not counted by `GRHChi`.
-/

namespace AST.LEFM.RH

open Complex

variable {N : ℕ} [NeZero N]

/-- The conductor of a character of nonzero level is nonzero. -/
instance conductor_neZero (χ : DirichletCharacter ℂ N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

theorem primitiveCharacter_ne_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h
  apply hχ
  rw [← χ.changeLevel_primitiveCharacter, h, map_one]

/-- An Euler factor `1 − ψ(p) p^{−s}` does not vanish for `Re s > 0`. -/
theorem eulerFactor_ne_zero {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 0 < s.re) : 1 - ψ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ψ p * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hn : ‖ψ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖ψ p‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one ψ _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hpow
  rw [h1, norm_one] at hn
  exact lt_irrefl _ hn

/-- `L(s, χ) = L(s, χ*) · ∏_{p ∣ N} (1 − χ*(p) p^{−s})` for `χ ≠ 1` (Mathlib's `LFunction_changeLevel`). -/
theorem LFunction_eq_primitive (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ s = DirichletCharacter.LFunction χ.primitiveCharacter s *
      ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (Or.inl (primitiveCharacter_ne_one χ hχ))
  rw [χ.changeLevel_primitiveCharacter] at h
  exact h

/-- GRH for the primitive character gives GRH for every character it induces. -/
theorem grhChi_of_primitive (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hG : GRHChi χ.primitiveCharacter) :
    GRHChi χ := by
  intro s hs hz
  rw [LFunction_eq_primitive χ hχ s, mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact hG s hs hz
  · rw [Finset.prod_eq_zero_iff] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    exact absurd hp0 (eulerFactor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hs)

/-- **GRH for every Dirichlet character `χ ≠ 1` from one bound**, machine-checked: if `ψ(x, χ*) = O(x^{1/2+ε})`
for every `ε > 0`, where `χ*` is the primitive character inducing `χ`, then every zero of `L(s, χ)` with
`Re s > 0` has `Re s = 1/2`. -/
theorem grhChi_all_of_psiChiBoundEps (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hψ : PsiChiBoundEps χ.primitiveCharacter) : GRHChi χ :=
  grhChi_of_primitive χ hχ
    (grhChi_of_psiChiBoundEps χ.primitiveCharacter_isPrimitive (primitiveCharacter_ne_one χ hχ) hψ)

/-- The same from `F_{χ*}(n) = O(n^ε)` for every `ε > 0`. -/
theorem grhChi_all_of_twistFBoundEps (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hF : TwistFBoundEps χ.primitiveCharacter) : GRHChi χ :=
  grhChi_of_primitive χ hχ
    (grhChi_of_twistFBoundEps χ.primitiveCharacter_isPrimitive (primitiveCharacter_ne_one χ hχ) hF)

/-- **All characters of a modulus at once**: if the bound holds for every primitive character `≠ 1` of
conductor dividing `N`, GRH holds for every character `χ ≠ 1` mod `N`. -/
theorem grhChi_mod_of_psiChiBoundEps
    (h : ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 → PsiChiBoundEps χ.primitiveCharacter) :
    ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 → GRHChi χ :=
  fun χ hχ => grhChi_all_of_psiChiBoundEps χ hχ (h χ hχ)

end AST.LEFM.RH
