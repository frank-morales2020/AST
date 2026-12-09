import AST.RHSqrtSum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# AST.LEFM — Step 1: the block bound controls the partial sums (version 12)

`blockF n = Σ_{k ≤ n} Λ(k)/√k − 2√n`. A uniform block bound `|D(a, b]| ≤ C log² b` (`b ≤ 2a`) gives,
by telescoping along the dyadic chain `2, 4, …, 2^K, n` (`K = ⌊log₂ n⌋`),
`|blockF n| ≤ |blockF 2| + (C / log 2) log³ n`.
-/

namespace AST.LEFM.RH

/-- `F(n) = Σ_{k=1}^{n} Λ(k)/√k − 2√n`, the deviation of the block `(0, n]`. -/
noncomputable def blockF (n : ℕ) : ℝ :=
  blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 0 n

theorem chain_point_mono (n : ℕ) : ∀ i, min (2 ^ (i + 1)) n ≤ min (2 ^ (i + 1 + 1)) n := by
  intro i
  exact min_le_min_right n (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Every block of the dyadic chain obeys the block bound with `log² n` in place of `log² b`. -/
theorem chain_block_le {C : ℝ} (hC : 0 ≤ C) (hB : BlockBound C) (n i : ℕ) (hn : 2 ≤ n)
    (hi : i < Nat.log 2 n) :
    |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t)
        (min (2 ^ (i + 1)) n) (min (2 ^ (i + 1 + 1)) n)| ≤ C * Real.log n ^ 2 := by
  have hpow : 2 ^ (i + 1) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 (by omega))
  rw [min_eq_left hpow]
  have hb_le : min (2 ^ (i + 1 + 1)) n ≤ n := min_le_right _ _
  have hb_ge : 2 ^ (i + 1) ≤ min (2 ^ (i + 1 + 1)) n :=
    le_min (Nat.pow_le_pow_right (by norm_num) (by omega)) hpow
  have h2a : 2 ≤ 2 ^ (i + 1) := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ i + 1 by omega)
  rcases eq_or_lt_of_le hb_ge with heq | hlt
  · rw [← heq, blockDev_self, abs_zero]
    exact mul_nonneg hC (sq_nonneg _)
  · have hb2 : min (2 ^ (i + 1 + 1)) n ≤ 2 * 2 ^ (i + 1) :=
      le_trans (min_le_left _ _) (le_of_eq (pow_succ' 2 (i + 1)))
    refine le_trans (hB (2 ^ (i + 1)) (min (2 ^ (i + 1 + 1)) n) h2a hlt hb2) ?_
    apply mul_le_mul_of_nonneg_left _ hC
    have hb1 : (1 : ℝ) ≤ (min (2 ^ (i + 1 + 1)) n : ℕ) := by
      exact_mod_cast le_trans (by omega : 1 ≤ 2) (le_trans h2a hb_ge)
    have hlogb : 0 ≤ Real.log (min (2 ^ (i + 1 + 1)) n : ℕ) := Real.log_nonneg hb1
    have hlogbn : Real.log (min (2 ^ (i + 1 + 1)) n : ℕ) ≤ Real.log n :=
      Real.log_le_log (by linarith) (by exact_mod_cast hb_le)
    exact pow_le_pow_left₀ hlogb hlogbn 2

/-- Telescoping along the dyadic chain from `2` to `n`. -/
theorem blockDev_two_le {C : ℝ} (hC : 0 ≤ C) (hB : BlockBound C) (n : ℕ) (hn : 2 ≤ n) :
    |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 2 n|
      ≤ (Nat.log 2 n : ℝ) * (C * Real.log n ^ 2) := by
  have h := blockDev_chain_bound (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t)
    (fun i => min (2 ^ (i + 1)) n) (chain_point_mono n) (Nat.log 2 n) (C * Real.log n ^ 2)
    (fun i hi => chain_block_le hC hB n i hn hi)
  have h' : |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t)
      (min (2 ^ (0 + 1)) n) (min (2 ^ (Nat.log 2 n + 1)) n)| ≤ (Nat.log 2 n : ℝ) * (C * Real.log n ^ 2) := h
  have e0 : min (2 ^ (0 + 1)) n = 2 := min_eq_left (by simpa using hn)
  have eK : min (2 ^ (Nat.log 2 n + 1)) n = n :=
    min_eq_right (Nat.lt_pow_succ_log_self (by norm_num) n).le
  rw [e0, eK] at h'
  exact h'

/-- **Step 1.** The block bound gives `|F(n)| ≤ |F(2)| + (C / log 2) log³ n` for `n ≥ 2`. -/
theorem blockF_bound {C : ℝ} (hC : 0 ≤ C) (hB : BlockBound C) (n : ℕ) (hn : 2 ≤ n) :
    |blockF n| ≤ |blockF 2| + C / Real.log 2 * Real.log n ^ 3 := by
  have hsplit : blockF n = blockF 2
      + blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 2 n :=
    blockDev_add (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 0 2 n (by norm_num) hn
  have hk : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have h := Real.natLog_le_logb n 2
    simpa [Real.logb] using h
  have hD := blockDev_two_le hC hB n hn
  have hpos : 0 ≤ C * Real.log n ^ 2 := mul_nonneg hC (sq_nonneg _)
  have hD' : |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 2 n|
      ≤ C / Real.log 2 * Real.log n ^ 3 := by
    calc _ ≤ (Nat.log 2 n : ℝ) * (C * Real.log n ^ 2) := hD
      _ ≤ Real.log n / Real.log 2 * (C * Real.log n ^ 2) := mul_le_mul_of_nonneg_right hk hpos
      _ = C / Real.log 2 * Real.log n ^ 3 := by ring
  rw [hsplit]
  calc _ ≤ |blockF 2| + |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 2 n| :=
        abs_add_le _ _
    _ ≤ |blockF 2| + C / Real.log 2 * Real.log n ^ 3 := by linarith

end AST.LEFM.RH
