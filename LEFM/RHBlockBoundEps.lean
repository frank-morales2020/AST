import AST.RHContinuation

/-!
# AST.LEFM — a weaker hypothesis that still implies RH (version 14)

The V12 proof of `BlockBound C → RiemannHypothesis` uses only one consequence of the block bound: the partial
sums of `c(k) = (Λ(k) − 1)/√k + δ(k)` are `O(t^δ)` for every `δ > 0`. This file proves the reduction from the
much weaker hypothesis

  `BlockBoundEps`: for every `ε > 0` there is `C` with `|D(a, b]| ≤ C · b^ε` for every block `2 ≤ a < b ≤ 2a`,

and shows that `BlockBound C` implies it (`log² b ≤ (4/ε²) b^ε`). `BlockBoundEps` is still equivalent to RH
(classically, RH gives `ψ(x) − x = O(x^{1/2+ε})`; that converse is not formalized here).
-/

namespace AST.LEFM.RH

open Filter Asymptotics MeasureTheory

/-- The block bound with a power of `b` in place of `log² b`. -/
def BlockBoundPow (C ε : ℝ) : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a < b → b ≤ 2 * a →
    |blockDev (fun n => vonM n / Real.sqrt n) (fun t => 2 * Real.sqrt t) a b| ≤ C * (b : ℝ) ^ ε

/-- The ε-form of the block bound: for every `ε > 0` some constant works. -/
def BlockBoundEps : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, BlockBoundPow C ε

/-- `log² x ≤ (4/ε²) x^ε` for `x ≥ 1`. -/
theorem log_sq_le_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ^ 2 ≤ 4 / ε ^ 2 * x ^ ε := by
  have hx0 : 0 < x := by linarith
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (ε / 2) / (ε / 2) := by
    first
      | exact Real.log_le_rpow_div (by linarith) (by linarith)
      | (have hy : 0 < x ^ (ε / 2) := Real.rpow_pos_of_pos hx0 _
         have hl : Real.log (x ^ (ε / 2)) = ε / 2 * Real.log x := Real.log_rpow hx0 _
         have h2 := Real.log_le_sub_one_of_pos hy
         rw [hl] at h2
         rw [le_div_iff₀ (by linarith)]
         nlinarith)
  have hsq : (x ^ (ε / 2)) ^ 2 = x ^ ε := by
    rw [sq, ← Real.rpow_add hx0]
    congr 1
    ring
  have hne : ε ≠ 0 := ne_of_gt hε
  have hdiv : (x ^ (ε / 2) / (ε / 2)) ^ 2 = 4 / ε ^ 2 * (x ^ (ε / 2)) ^ 2 := by
    first
      | ring
      | (field_simp; ring)
      | field_simp
  calc Real.log x ^ 2 ≤ (x ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 / ε ^ 2 * (x ^ (ε / 2)) ^ 2 := hdiv
    _ = 4 / ε ^ 2 * x ^ ε := by rw [hsq]

/-- The V11 block bound implies its ε-form: `BlockBoundEps` is the weaker hypothesis. -/
theorem blockBoundEps_of_blockBound (h : ∃ C : ℝ, BlockBound C) : BlockBoundEps := by
  obtain ⟨C, hC⟩ := h
  intro ε hε
  refine ⟨max C 0 * (4 / ε ^ 2), ?_⟩
  intro a b ha hab hb2
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have h1 := hC a b ha hab hb2
  have h2 : C * Real.log b ^ 2 ≤ max C 0 * Real.log b ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have h3 : max C 0 * Real.log b ^ 2 ≤ max C 0 * (4 / ε ^ 2 * (b : ℝ) ^ ε) :=
    mul_le_mul_of_nonneg_left (log_sq_le_rpow hb1 hε) (le_max_right _ _)
  calc _ ≤ C * Real.log b ^ 2 := h1
    _ ≤ max C 0 * Real.log b ^ 2 := h2
    _ ≤ max C 0 * (4 / ε ^ 2 * (b : ℝ) ^ ε) := h3
    _ = max C 0 * (4 / ε ^ 2) * (b : ℝ) ^ ε := by ring

/-- Every block of the dyadic chain obeys the power bound with `n^ε` in place of `b^ε`. -/
theorem chain_block_le_pow {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hB : BlockBoundPow C ε) (n i : ℕ)
    (hn : 2 ≤ n) (hi : i < Nat.log 2 n) :
    |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t)
        (min (2 ^ (i + 1)) n) (min (2 ^ (i + 1 + 1)) n)| ≤ C * (n : ℝ) ^ ε := by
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
    exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hb2 : min (2 ^ (i + 1 + 1)) n ≤ 2 * 2 ^ (i + 1) :=
      le_trans (min_le_left _ _) (le_of_eq (pow_succ' 2 (i + 1)))
    refine le_trans (hB (2 ^ (i + 1)) (min (2 ^ (i + 1 + 1)) n) h2a hlt hb2) ?_
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hb_le) hε

/-- Telescoping along the dyadic chain from `2` to `n`. -/
theorem blockDev_two_le_pow {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hB : BlockBoundPow C ε) (n : ℕ)
    (hn : 2 ≤ n) :
    |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 2 n|
      ≤ (Nat.log 2 n : ℝ) * (C * (n : ℝ) ^ ε) := by
  have h := blockDev_chain_bound (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t)
    (fun i => min (2 ^ (i + 1)) n) (chain_point_mono n) (Nat.log 2 n) (C * (n : ℝ) ^ ε)
    (fun i hi => chain_block_le_pow hC hε hB n i hn hi)
  have h' : |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t)
      (min (2 ^ (0 + 1)) n) (min (2 ^ (Nat.log 2 n + 1)) n)| ≤ (Nat.log 2 n : ℝ) * (C * (n : ℝ) ^ ε) := h
  have e0 : min (2 ^ (0 + 1)) n = 2 := min_eq_left (by simpa using hn)
  have eK : min (2 ^ (Nat.log 2 n + 1)) n = n :=
    min_eq_right (Nat.lt_pow_succ_log_self (by norm_num) n).le
  rw [e0, eK] at h'
  exact h'

/-- Step 1 under the ε-form: `|F(n)| ≤ |F(2)| + (C / log 2) log n · n^ε` for `n ≥ 2`. -/
theorem blockF_bound_pow {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hB : BlockBoundPow C ε) (n : ℕ)
    (hn : 2 ≤ n) :
    |blockF n| ≤ |blockF 2| + C / Real.log 2 * (Real.log n * (n : ℝ) ^ ε) := by
  have hsplit : blockF n = blockF 2
      + blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 2 n :=
    blockDev_add (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 0 2 n (by norm_num) hn
  have hk : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have h := Real.natLog_le_logb n 2
    simpa [Real.logb] using h
  have hD := blockDev_two_le_pow hC hε hB n hn
  have hpos : 0 ≤ C * (n : ℝ) ^ ε := mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hD' : |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 2 n|
      ≤ C / Real.log 2 * (Real.log n * (n : ℝ) ^ ε) := by
    calc _ ≤ (Nat.log 2 n : ℝ) * (C * (n : ℝ) ^ ε) := hD
      _ ≤ Real.log n / Real.log 2 * (C * (n : ℝ) ^ ε) := mul_le_mul_of_nonneg_right hk hpos
      _ = C / Real.log 2 * (Real.log n * (n : ℝ) ^ ε) := by ring
  rw [hsplit]
  calc _ ≤ |blockF 2| + |blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 2 n| :=
        abs_add_le _ _
    _ ≤ |blockF 2| + C / Real.log 2 * (Real.log n * (n : ℝ) ^ ε) := by linarith

/-- The partial sums of `c` under the ε-form. -/
theorem norm_sum_coeffC_le_pow {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hB : BlockBoundPow C ε) (n : ℕ)
    (hn : 2 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, coeffC k‖ ≤ (|blockF 2| + 3) + C / Real.log 2 * (Real.log n * (n : ℝ) ^ ε) := by
  rw [sum_coeffC n (by omega), Complex.norm_real, Real.norm_eq_abs]
  have h1 := blockF_bound_pow hC hε hB n hn
  have h2 := sqrtGap_abs_le n
  have h3 := abs_add_le (blockF n + sqrtGap n) 1
  have h4 := abs_add_le (blockF n) (sqrtGap n)
  rw [abs_one] at h3
  linarith

/-- `A(t) = O(t^δ)` for every `δ > 0`, from the ε-form with `ε = δ/2`. -/
theorem stepA_isBigO_of_eps (hB : BlockBoundEps) {δ : ℝ} (hδ : 0 < δ) :
    stepA =O[atTop] fun t : ℝ => t ^ δ := by
  obtain ⟨C0, hC0⟩ := hB (δ / 2) (by linarith)
  have hε : (0 : ℝ) ≤ δ / 2 := by linarith
  have hC : BlockBoundPow (max C0 0) (δ / 2) := by
    intro a b ha hab hb2
    exact le_trans (hC0 a b ha hab hb2)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hlo : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ (δ / 2)‖ := by
    first
      | exact (isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < δ / 2)).bound one_pos
      | exact (isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < δ / 2)).def one_pos
      | exact (Real.isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < δ / 2)).bound one_pos
      | (have h := (isLittleO_log_rpow_rpow_atTop 1 (by linarith : (0 : ℝ) < δ / 2)).bound one_pos
         filter_upwards [h] with x hx
         simpa [Real.rpow_one] using hx)
  apply IsBigO.of_bound ((|blockF 2| + 3) + max C0 0 / Real.log 2)
  filter_upwards [eventually_ge_atTop (8 : ℝ), hlo] with t ht hlt
  have ht0 : 0 < t := by linarith
  have hn8 : 8 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hnt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
  have hn8r : (8 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hn8
  have hb := norm_sum_coeffC_le_pow (le_max_right C0 0) hε hC ⌊t⌋₊ (by omega)
  have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlognt : Real.log ⌊t⌋₊ ≤ Real.log t := Real.log_le_log (by linarith) hnt
  have hpow : (⌊t⌋₊ : ℝ) ^ (δ / 2) ≤ t ^ (δ / 2) := Real.rpow_le_rpow (by linarith) hnt hε
  have hpow0 : 0 ≤ (⌊t⌋₊ : ℝ) ^ (δ / 2) := Real.rpow_nonneg (by linarith) _
  have htε0 : 0 ≤ t ^ (δ / 2) := Real.rpow_nonneg ht0.le _
  have hlt' : Real.log t ≤ t ^ (δ / 2) := by
    have h : ‖Real.log t‖ ≤ 1 * ‖t ^ (δ / 2)‖ := hlt
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg htε0] at h
    exact le_trans (le_abs_self _) h
  have hsq : t ^ (δ / 2) * t ^ (δ / 2) = t ^ δ := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  have hδ1 : 1 ≤ t ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hnorm : ‖t ^ δ‖ = t ^ δ := Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)
  rw [hnorm]
  have hK1 : 0 ≤ max C0 0 / Real.log 2 :=
    div_nonneg (le_max_right _ _) (Real.log_nonneg (by norm_num))
  have hprod : Real.log ⌊t⌋₊ * (⌊t⌋₊ : ℝ) ^ (δ / 2) ≤ t ^ δ := by
    calc Real.log ⌊t⌋₊ * (⌊t⌋₊ : ℝ) ^ (δ / 2) ≤ Real.log t * t ^ (δ / 2) :=
          mul_le_mul hlognt hpow hpow0 hlogt0
      _ ≤ t ^ (δ / 2) * t ^ (δ / 2) := mul_le_mul_of_nonneg_right hlt' htε0
      _ = t ^ δ := hsq
  have e1 : max C0 0 / Real.log 2 * (Real.log ⌊t⌋₊ * (⌊t⌋₊ : ℝ) ^ (δ / 2))
      ≤ max C0 0 / Real.log 2 * t ^ δ :=
    mul_le_mul_of_nonneg_left hprod hK1
  have hK0 : 0 ≤ |blockF 2| + 3 := by positivity
  have e2 : |blockF 2| + 3 ≤ (|blockF 2| + 3) * t ^ δ := le_mul_of_one_le_right hK0 hδ1
  show ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffC k‖ ≤ ((|blockF 2| + 3) + max C0 0 / Real.log 2) * t ^ δ
  rw [add_mul]
  linarith

/-- `G = −ζ'/ζ` for `Re s > 2`, under the ε-form. -/
theorem logDerivG_eq_of_eps (hB : BlockBoundEps) {s : ℂ} (hs : 2 < s.re) :
    logDerivG s = - deriv riemannZeta s / riemannZeta s := by
  unfold logDerivG
  set w : ℂ := s - ((1 / 2 : ℝ) : ℂ) with hw
  have hwre : w.re = s.re - 1 / 2 := by
    rw [hw, Complex.sub_re, Complex.ofReal_re]
  have hsw : w + ((1 / 2 : ℝ) : ℂ) = s := by
    rw [hw]
    ring
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, coeffC k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have h := (stepA_isBigO_of_eps hB one_pos).comp_tendsto tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, stepA, Nat.floor_natCast] using h
  have hint := LSeries_eq_mul_integral coeffC zero_le_one (by rw [hwre]; linarith)
    (LSeriesSummable_coeffC (by rw [hwre]; linarith)) hO
  have hL : LSeries coeffC w = w * mellinA (-w) := by
    rw [hint, mellinA_eq_integral]
  have hL2 := LSeries_coeffC (w := w) (by rw [hwre]; linarith)
  rw [hsw] at hL2
  have hΛ := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (by linarith : 1 < s.re)
  rw [← hΛ, ← hL, hL2]
  ring

/-- `G` is analytic on `Re s > 1/2`, `s ≠ 1`, under the ε-form. -/
theorem logDerivG_analytic_of_eps (hB : BlockBoundEps) :
    AnalyticOnNhd ℂ logDerivG halfPlaneMinusOne := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_halfPlaneMinusOne
  intro s hs
  obtain ⟨hs1, hs2⟩ := mem_halfPlaneMinusOne.mp hs
  apply DifferentiableAt.differentiableWithinAt
  have hre : (-(s - ((1 / 2 : ℝ) : ℂ))).re = -(s.re - 1 / 2) := by
    rw [Complex.neg_re, Complex.sub_re, Complex.ofReal_re]
  have hδpos : 0 < (s.re - 1 / 2) / 2 := by linarith
  have hmel : DifferentiableAt ℂ mellinA (-(s - ((1 / 2 : ℝ) : ℂ))) := by
    apply mellin_differentiableAt_of_isBigO_rpow (a := -((s.re - 1 / 2) / 2))
      (b := -(s.re - 1 / 2) - 1) stepA_locInt
    · simpa only [neg_neg] using stepA_isBigO_of_eps hB hδpos
    · rw [hre]
      linarith
    · exact stepA_isBigO_zero _
    · rw [hre]
      linarith
  have hinner : DifferentiableAt ℂ (fun z : ℂ => -(z - ((1 / 2 : ℝ) : ℂ))) s :=
    (differentiableAt_id.sub_const _).neg
  have hζ := differentiableAt_riemannZeta hs2
  unfold logDerivG
  exact (((differentiableAt_id.sub_const _).mul (hmel.comp s hinner)).add hζ).sub_const 1

/-- The ε-form continues `−ζ'/ζ` to `Re s > 1/2`, `s ≠ 1`. -/
theorem logDerivContinues_of_blockBoundEps (hB : BlockBoundEps) : LogDerivContinues :=
  ⟨logDerivG, logDerivG_analytic_of_eps hB, fun _ hs => logDerivG_eq_of_eps hB hs⟩

/-- **The sharper reduction.** If every block deviation is `O_ε(b^ε)` for every `ε > 0`, then RH. -/
theorem riemannHypothesis_of_blockBoundEps (hB : BlockBoundEps) : RiemannHypothesis :=
  riemannHypothesis_of_logDerivContinues (logDerivContinues_of_blockBoundEps hB)

end AST.LEFM.RH
