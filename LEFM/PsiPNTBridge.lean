import AST.GRHPartialSum
import AST.PsiPNT

/-!
# AST.LEFM — the prime number theorem in the ladder's own terms (version 25)

`PsiPNT.lean` imports Mathlib only. This file identifies its definitions with the ones the RH and GRH layers use:
`vonM = Λ` (`vonM_eq_vonMangoldt`), `psiN = psiPNT`, `psiChi = psiChiPNT`, and restates the two theorems for `psiN`
and `psiChi`:

* `psiN_sub_le`: `|ψ(n) − n| ≤ ε n` for all large `n` (the hypothesis `PsiBoundEps` asks for `C n^{1/2+ε}`);
* `psiChi_le`: `‖ψ(n, χ)‖ ≤ ε n` for all large `n`, every `χ ≠ 1` (the rung `θ` asks for `C n^{θ+ε}`).
-/

namespace AST.LEFM.RH

open Filter Topology

/-- AST's `vonM` is Mathlib's `Λ`. -/
theorem vonM_eq_vonMangoldt (k : ℕ) : vonM k = ArithmeticFunction.vonMangoldt k := by
  first
    | (unfold vonM; rw [ArithmeticFunction.vonMangoldt_apply]; split_ifs <;> rfl)
    | (by_cases h : IsPrimePow k <;> simp [vonM, ArithmeticFunction.vonMangoldt_apply, h])

/-- `psiN = psiPNT`. -/
theorem psiN_eq_psiPNT (n : ℕ) : psiN n = psiPNT n := by
  unfold psiN psiPNT
  exact Finset.sum_congr rfl (fun k _ => vonM_eq_vonMangoldt k)

/-- **The prime number theorem** for `psiN`: `ψ(n)/n → 1`. -/
theorem tendsto_psiN_div : Tendsto (fun n : ℕ => psiN n / (n : ℝ)) atTop (𝓝 1) := by
  refine Tendsto.congr (fun n => ?_) tendsto_psiPNT_div
  rw [psiN_eq_psiPNT]

/-- **The prime number theorem** for `psiN`, `ε` form. -/
theorem psiN_sub_le (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → |psiN n - (n : ℝ)| ≤ ε * n := by
  obtain ⟨n₀, h⟩ := psiPNT_sub_le ε hε
  exact ⟨n₀, fun n hn => by rw [psiN_eq_psiPNT]; exact h n hn⟩

variable {N : ℕ} [NeZero N]

/-- `psiChi = psiChiPNT`: the same definition. -/
theorem psiChi_eq_psiChiPNT (χ : DirichletCharacter ℂ N) (n : ℕ) : psiChi χ n = psiChiPNT χ n := by
  first
    | rfl
    | (unfold psiChi psiChiPNT chiLam chiLamPNT; rfl)

/-- **The prime number theorem for `ψ(x, χ)`** in the ladder's terms: `ψ(n, χ)/n → 0` for `χ ≠ 1`. -/
theorem tendsto_psiChi_div (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Tendsto (fun n : ℕ => psiChi χ n / (n : ℂ)) atTop (𝓝 0) := by
  refine Tendsto.congr (fun n => ?_) (tendsto_psiChiPNT_div χ hχ)
  rw [psiChi_eq_psiChiPNT]

/-- **The prime number theorem for `ψ(x, χ)`**, `ε` form, in the ladder's terms. -/
theorem psiChi_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ‖psiChi χ n‖ ≤ ε * n := by
  obtain ⟨n₀, h⟩ := psiChiPNT_le χ hχ ε hε
  exact ⟨n₀, fun n hn => by rw [psiChi_eq_psiChiPNT]; exact h n hn⟩

end AST.LEFM.RH
