import AST.RHConnes

/-!
# AST.LEFM — the Schur step of the certified Weil-positivity bound (version 7)

Section 3N proves `QW_c(f, f) ≥ ε₀ ‖f‖²` for the full truncated Weil form by splitting
`f = p + q` (low modes, tail). With `P = pᵀ(E - ε₀)p`, `β = ‖Bᵀp‖`, `r = ‖q‖` and a
tail weight `s = τ - ε₀ > 0`, the interval-arithmetic certificate `E - ε₀ - BBᵀ/s ≻ 0`
gives `β² ≤ s P`. These theorems are the exact scalar algebra that turns that
certificate into the lower bound. The matrix certificate itself is computed in Arb.
-/

namespace AST.LEFM.RH

/-- Weighted Cauchy–Schwarz, multiplied out: the cross term is never worse than `-a² - t²b²`. -/
theorem weighted_cauchy (a b t : ℝ) : -(a ^ 2) - t ^ 2 * b ^ 2 ≤ t * (2 * a * b) := by
  nlinarith [sq_nonneg (a + t * b)]

/-- The Schur step: if `β² ≤ s P` and `s > 0`, then `P - 2βr + s r² ≥ 0` for every `r`. -/
theorem weil_block_certificate (P β r s : ℝ) (hs : 0 < s) (hC : β ^ 2 ≤ s * P) :
    0 ≤ P - 2 * β * r + s * r ^ 2 := by
  have h2 : s * (P - 2 * β * r + s * r ^ 2) = (s * r - β) ^ 2 + (s * P - β ^ 2) := by ring
  have h3 : 0 ≤ s * (P - 2 * β * r + s * r ^ 2) := by
    rw [h2]
    nlinarith [sq_nonneg (s * r - β)]
  by_contra hneg
  push_neg at hneg
  have h4 : s * (P - 2 * β * r + s * r ^ 2) < 0 := mul_neg_of_pos_of_neg hs hneg
  linarith

/-- The certified bound: the Schur step plus the split of the form gives `ε₀ ‖f‖² ≤ QW(f, f)`. -/
theorem weil_certificate_uniform (Q P β r s pn e : ℝ) (hs : 0 < s) (hC : β ^ 2 ≤ s * P)
    (hQ : P - 2 * β * r + s * r ^ 2 ≤ Q - e * (pn + r ^ 2)) : e * (pn + r ^ 2) ≤ Q := by
  have h := weil_block_certificate P β r s hs hC
  linarith

end AST.LEFM.RH
