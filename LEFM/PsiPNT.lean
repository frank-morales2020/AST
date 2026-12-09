import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Complex.Norm
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Monoid

/-!
# AST.LEFM — the prime number theorem for `ψ(x)` and `ψ(x, χ)` (version 25)

The ladder of `GRHTheta.lean` starts at the rung `θ = 1`, `ψ(x, χ) = O(x^{1+ε})`, which holds trivially. This file
proves the first unconditional improvement, from Mathlib's prime number theorem (`Chebyshev.tendsto_psi_div_atTop`,
`ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop`, both through the Wiener–Ikehara theorem):

* `tendsto_psiPNT_div`, `psiPNT_sub_le`: `ψ(n)/n → 1`, i.e. `|ψ(n) − n| ≤ ε n` for all large `n`;
* `tendsto_psiChiPNT_div`, `psiChiPNT_le`: for every Dirichlet character `χ ≠ 1`, `ψ(n, χ)/n → 0`, i.e.
  `‖ψ(n, χ)‖ ≤ ε n` for all large `n`.

The proof for `χ` splits `χ(k)Λ(k)` over the residue classes `a mod N` (`chiLamPNT_eq_sum`), applies the prime number
theorem in each invertible class, and sums with `Σ_a χ(a) = 0` (`MulChar.sum_eq_zero_of_ne_one`).

`psiPNT` and `chiLamPNT`, `psiChiPNT` are the definitions of `psiN`, `chiLam`, `psiChi` with Mathlib's `Λ`; the file
imports Mathlib only, and `PsiPNTBridge.lean` identifies the two sets of definitions.
-/

namespace AST.LEFM.RH

open Filter Topology

/-- `ψ(n) = Σ_{1 ≤ k ≤ n} Λ(k)` with Mathlib's von Mangoldt function. -/
noncomputable def psiPNT (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k

/-- `psiPNT` is Mathlib's Chebyshev function at integers. -/
theorem psiPNT_eq_psi (n : ℕ) : psiPNT n = Chebyshev.psi (n : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  unfold psiPNT
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
  · simp only [Finset.mem_Icc] at hk ⊢
    omega
  · have h0 : k = 0 := by
      simp only [Finset.mem_Icc] at hk hk'
      omega
    subst h0
    simp

/-- **The prime number theorem**: `ψ(n)/n → 1`. -/
theorem tendsto_psiPNT_div : Tendsto (fun n : ℕ => psiPNT n / (n : ℝ)) atTop (𝓝 1) := by
  have h := Chebyshev.tendsto_psi_div_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine Tendsto.congr (fun n => ?_) h
  first
    | simp only [Function.comp_apply, psiPNT_eq_psi]
    | simp [Function.comp, psiPNT_eq_psi]

/-- **The prime number theorem**, `ε` form: `|ψ(n) − n| ≤ ε n` for all large `n`. -/
theorem psiPNT_sub_le (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → |psiPNT n - (n : ℝ)| ≤ ε * n := by
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp tendsto_psiPNT_div) ε hε
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hpos : (0 : ℝ) < n := by linarith
  have H := hn₀ n (le_trans (le_max_left _ _) hn)
  have h1 : |psiPNT n / (n : ℝ) - 1| < ε := by
    first
      | simpa only [Real.dist_eq] using H
      | simpa [Real.dist_eq] using H
  have he : psiPNT n / (n : ℝ) - 1 = (psiPNT n - n) / n := by
    rw [sub_div, div_self hpos.ne']
  rw [he, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at h1
  exact le_of_lt h1

variable {N : ℕ} [NeZero N]

/-- `χ(k) Λ(k)`, as `chiLam`. -/
noncomputable def chiLamPNT (χ : DirichletCharacter ℂ N) : ℕ → ℂ :=
  fun n => χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-- `ψ(n, χ) = Σ_{1 ≤ k ≤ n} χ(k) Λ(k)`, as `psiChi`. -/
noncomputable def psiChiPNT (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, chiLamPNT χ k

/-- The average of `Λ` over the class `a mod N` up to `n`. -/
noncomputable def rcAvg (a : ZMod N) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt.residueClass a k) / (n : ℝ)

/-- `χ(k) Λ(k) = Σ_a χ(a) Λ_a(k)`, `Λ_a` the von Mangoldt function restricted to the class `a`. -/
theorem chiLamPNT_eq_sum (χ : DirichletCharacter ℂ N) (k : ℕ) :
    chiLamPNT χ k = ∑ a : ZMod N, χ a * ((ArithmeticFunction.vonMangoldt.residueClass a k : ℝ) : ℂ) := by
  classical
  rw [Finset.sum_eq_single (k : ZMod N)]
  · have hmem : k ∈ {n : ℕ | (n : ZMod N) = (k : ZMod N)} := by
      first
        | exact rfl
        | simp
    have hk : ArithmeticFunction.vonMangoldt.residueClass (k : ZMod N) k = ArithmeticFunction.vonMangoldt k :=
      Set.indicator_of_mem hmem _
    unfold chiLamPNT
    rw [hk]
  · intro b _ hb
    have hmem : k ∉ {n : ℕ | (n : ZMod N) = b} := by
      intro h
      first
        | exact hb (Eq.symm h)
        | (simp only [Set.mem_ofPred_eq] at h; exact hb h.symm)
        | simp_all
    have hb' : ArithmeticFunction.vonMangoldt.residueClass b k = 0 :=
      Set.indicator_of_notMem hmem _
    rw [hb']
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `ψ(n, χ) = Σ_a χ(a) Σ_{k ≤ n} Λ_a(k)`. -/
theorem psiChiPNT_eq_sum (χ : DirichletCharacter ℂ N) (n : ℕ) :
    psiChiPNT χ n = ∑ a : ZMod N, χ a *
      (((∑ k ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt.residueClass a k : ℝ)) : ℂ) := by
  unfold psiChiPNT
  simp only [chiLamPNT_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.mul_sum, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
  · simp only [Finset.mem_Icc] at hk ⊢
    omega
  · have h0 : k = 0 := by
      simp only [Finset.mem_Icc] at hk hk'
      omega
    subst h0
    simp

/-- `ψ(n, χ)/n = Σ_a χ(a) · (average of `Λ` over the class `a`)`. -/
theorem psiChiPNT_div_eq (χ : DirichletCharacter ℂ N) (n : ℕ) :
    psiChiPNT χ n / (n : ℂ) = ∑ a : ZMod N, χ a * ((rcAvg a n : ℝ) : ℂ) := by
  rw [psiChiPNT_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold rcAvg
  first
    | (rw [Complex.ofReal_div, Complex.ofReal_natCast, mul_div_assoc])
    | (push_cast; ring)
    | simp [mul_div_assoc]

/-- The prime number theorem in the class `a`: the average tends to `1/φ(N)` for `a` a unit; `χ(a) = 0` otherwise. -/
theorem tendsto_chi_mul_rcAvg (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    Tendsto (fun n : ℕ => χ a * ((rcAvg a n : ℝ) : ℂ)) atTop
      (𝓝 (χ a * (((Nat.totient N : ℝ)⁻¹ : ℝ) : ℂ))) := by
  by_cases ha : IsUnit a
  · have h1 := (ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : Tendsto (fun n : ℕ => rcAvg a n) atTop (𝓝 ((Nat.totient N : ℝ)⁻¹)) := by
      refine Tendsto.congr (fun n => ?_) h1
      unfold rcAvg
      first
        | simp only [Function.comp_apply, Nat.floor_natCast]
        | simp [Function.comp]
    exact ((Complex.continuous_ofReal.tendsto _).comp h2).const_mul (χ a)
  · simp only [MulChar.map_nonunit χ ha, zero_mul]
    exact tendsto_const_nhds

/-- **The prime number theorem for `ψ(x, χ)`**: for every Dirichlet character `χ ≠ 1`, `ψ(n, χ)/n → 0`. -/
theorem tendsto_psiChiPNT_div (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Tendsto (fun n : ℕ => psiChiPNT χ n / (n : ℂ)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ => ∑ a : ZMod N, χ a * ((rcAvg a n : ℝ) : ℂ)) atTop
      (𝓝 (∑ a : ZMod N, χ a * (((Nat.totient N : ℝ)⁻¹ : ℝ) : ℂ))) := by
    first
      | exact tendsto_finsetSum _ (fun a _ => tendsto_chi_mul_rcAvg χ a)
      | exact tendsto_finset_sum _ (fun a _ => tendsto_chi_mul_rcAvg χ a)
  have hzero : ∑ a : ZMod N, χ a * (((Nat.totient N : ℝ)⁻¹ : ℝ) : ℂ) = 0 := by
    rw [← Finset.sum_mul, MulChar.sum_eq_zero_of_ne_one hχ, zero_mul]
  rw [hzero] at hsum
  exact Tendsto.congr (fun n => (psiChiPNT_div_eq χ n).symm) hsum

/-- **The prime number theorem for `ψ(x, χ)`**, `ε` form: `‖ψ(n, χ)‖ ≤ ε n` for all large `n`, for every `χ ≠ 1`. -/
theorem psiChiPNT_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ‖psiChiPNT χ n‖ ≤ ε * n := by
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp (tendsto_psiChiPNT_div χ hχ)) ε hε
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hpos : (0 : ℝ) < n := by linarith
  have H := hn₀ n (le_trans (le_max_left _ _) hn)
  have h1 : ‖psiChiPNT χ n / (n : ℂ)‖ < ε := by
    first
      | simpa only [dist_eq_norm, sub_zero] using H
      | simpa only [dist_eq_norm_sub, sub_zero] using H
      | simpa using H
  rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hpos] at h1
  exact le_of_lt h1

end AST.LEFM.RH
