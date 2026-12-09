import AST.RHChebyshev
import AST.RHZeroFree
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.IsPrimePow

/-!
# AST.LEFM — Step 2: the block bound continues `-ζ'/ζ`, hence RH (version 12)

With `c(k) = (Λ(k) − 1)/√k + δ(k)` (so `c(1) = 0`), the partial sums are `F(n) + sqrtGap(n) + 1`,
which by Step 1 are `O(log³ n)`, hence `O(t^δ)` for every `δ > 0`. For `Re w > 1/2`,
`L(c, w) = L(Λ, w + 1/2) − ζ(w + 1/2) + 1`, and for `Re w > 1`, `L(c, w) = w · M(−w)`, `M` the Mellin
transform of the partial sums. `M(−w)` is analytic for `Re w > 0`, so
`G(s) = (s − 1/2) M(−(s − 1/2)) + ζ(s) − 1` is analytic on `Re s > 1/2`, `s ≠ 1`, and equals `-ζ'/ζ`
for `Re s > 2`. `RHZeroFree` then gives RH.
-/

namespace AST.LEFM.RH

open Filter Asymptotics MeasureTheory

theorem vonM_eq (k : ℕ) : vonM k = ArithmeticFunction.vonMangoldt k := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  unfold vonM
  split_ifs <;> rfl

/-- The coefficients `c(k) = (Λ(k) − 1)/√k + δ(k)`. -/
noncomputable def coeffC (k : ℕ) : ℂ :=
  (((vonM k - 1) / Real.sqrt k : ℝ) : ℂ) + LSeries.delta k

theorem coeffC_one : coeffC 1 = 0 := by
  have h : vonM 1 = 0 := by
    rw [vonM_eq]
    exact ArithmeticFunction.vonMangoldt_apply_one
  simp [coeffC, h, LSeries.delta]

/-- Partial sums of `c`: `F(n) + sqrtGap(n) + 1`. -/
theorem sum_coeffC (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, coeffC k = ((blockF n + sqrtGap n + 1 : ℝ) : ℂ) := by
  have hδ : ∑ k ∈ Finset.Icc 1 n, LSeries.delta k = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp [LSeries.delta]
    · intro b _ hb
      simp [LSeries.delta, hb]
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) h
  have hI : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    constructor <;> intro h <;> omega
  have hreal : ∑ k ∈ Finset.Icc 1 n, (vonM k - 1) / Real.sqrt k = blockF n + sqrtGap n := by
    unfold blockF blockDev sqrtGap
    rw [hI]
    simp only [sub_div, Finset.sum_sub_distrib, Nat.cast_zero, Real.sqrt_zero, mul_zero, sub_zero]
    ring
  unfold coeffC
  rw [Finset.sum_add_distrib, hδ, ← Complex.ofReal_sum, hreal, Complex.ofReal_add (blockF n + sqrtGap n) 1,
    Complex.ofReal_one]

theorem norm_sum_coeffC_le {C : ℝ} (hC : 0 ≤ C) (hB : BlockBound C) (n : ℕ) (hn : 2 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, coeffC k‖ ≤ (|blockF 2| + 3) + C / Real.log 2 * Real.log n ^ 3 := by
  rw [sum_coeffC n (by omega), Complex.norm_real, Real.norm_eq_abs]
  have h1 := blockF_bound hC hB n hn
  have h2 := sqrtGap_abs_le n
  have h3 := abs_add_le (blockF n + sqrtGap n) 1
  have h4 := abs_add_le (blockF n) (sqrtGap n)
  rw [abs_one] at h3
  linarith

/-- The partial-sum step function `A(t) = Σ_{k ≤ ⌊t⌋} c(k)`. -/
noncomputable def stepA (t : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffC k

theorem stepA_zero_of_le_one (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : stepA x = 0 := by
  have hfl : ⌊x⌋₊ ≤ 1 := le_trans (Nat.floor_le_floor hx1) (by simp)
  unfold stepA
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfl with h | h
  · rw [h]
    simp
  · rw [h, Finset.Icc_self, Finset.sum_singleton, coeffC_one]

theorem stepA_eventually_zero : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), stepA t = 0 := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun x hx => ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with t ht
  exact stepA_zero_of_le_one t ht.1 ht.2.le

theorem stepA_isBigO_zero (b : ℝ) : stepA =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (· ^ (-b)) := by
  apply IsBigO.of_bound 0
  filter_upwards [stepA_eventually_zero] with t ht
  rw [ht]
  simp

theorem stepA_locInt : LocallyIntegrableOn stepA (Set.Ioi 0) := by
  show LocallyIntegrableOn (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffC k) (Set.Ioi 0)
  have hg : LocallyIntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Ici 0) :=
    continuous_const.locallyIntegrable.locallyIntegrableOn _
  have h := locallyIntegrableOn_mul_sum_Icc coeffC (m := 1) (le_refl (0 : ℝ)) hg
  have h2 := h.mono_set Set.Ioi_subset_Ici_self
  simpa only [one_mul] using h2

/-- `A(t) = O(t^δ)` for every `δ > 0`, from Step 1. -/
theorem stepA_isBigO {C : ℝ} (hC : 0 ≤ C) (hB : BlockBound C) {δ : ℝ} (hδ : 0 < δ) :
    stepA =O[atTop] fun t : ℝ => t ^ δ := by
  have hK0 : 0 ≤ |blockF 2| + 3 := by positivity
  have hK1 : 0 ≤ C / Real.log 2 := div_nonneg hC (Real.log_nonneg (by norm_num))
  have hlog : (fun t : ℝ => Real.log t ^ 3) =O[atTop] fun t : ℝ => t ^ δ := by
    refine (isLittleO_log_rpow_rpow_atTop 3 hδ).isBigO.congr_left (fun t => ?_)
    first
      | exact_mod_cast Real.rpow_natCast (Real.log t) 3
      | norm_num
  refine IsBigO.trans ?_ hlog
  apply IsBigO.of_bound ((|blockF 2| + 3) + C / Real.log 2)
  filter_upwards [eventually_ge_atTop (8 : ℝ)] with t ht
  have hn8 : 8 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hnt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hn8r : (8 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hn8
  have hb := norm_sum_coeffC_le hC hB ⌊t⌋₊ (by omega)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog8 : Real.log 8 ≤ Real.log ⌊t⌋₊ := Real.log_le_log (by norm_num) hn8r
  have hlog1 : 1 ≤ Real.log ⌊t⌋₊ := by linarith [Real.log_two_gt_d9]
  have hlognt : Real.log ⌊t⌋₊ ≤ Real.log t := Real.log_le_log (by linarith) hnt
  have hcube : Real.log ⌊t⌋₊ ^ 3 ≤ Real.log t ^ 3 := pow_le_pow_left₀ (by linarith) hlognt 3
  have hone : (1 : ℝ) ≤ Real.log ⌊t⌋₊ ^ 3 := one_le_pow₀ hlog1
  have hnorm : ‖Real.log t ^ 3‖ = Real.log t ^ 3 :=
    Real.norm_of_nonneg (pow_nonneg (by linarith) 3)
  rw [hnorm]
  have e1 : (|blockF 2| + 3) * 1 ≤ (|blockF 2| + 3) * Real.log ⌊t⌋₊ ^ 3 :=
    mul_le_mul_of_nonneg_left hone hK0
  have e2 : ((|blockF 2| + 3) + C / Real.log 2) * Real.log ⌊t⌋₊ ^ 3
      ≤ ((|blockF 2| + 3) + C / Real.log 2) * Real.log t ^ 3 :=
    mul_le_mul_of_nonneg_left hcube (by linarith)
  show ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffC k‖ ≤ ((|blockF 2| + 3) + C / Real.log 2) * Real.log t ^ 3
  first
    | linarith
    | nlinarith [e1, e2, hb]

/-- `√n` as a complex power. -/
theorem sqrt_cast (n : ℕ) : ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- Dividing the coefficients by `√k` shifts the L-series by `1/2`. -/
theorem term_shift (f : ℕ → ℂ) (w : ℂ) (n : ℕ) :
    LSeries.term (fun k => f k / ((Real.sqrt k : ℝ) : ℂ)) w n
      = LSeries.term f (w + ((1 / 2 : ℝ) : ℂ)) n := by
  rcases eq_or_ne n 0 with h0 | hn
  · subst h0
    simp [LSeries.term]
  · rw [LSeries.term_def, LSeries.term_def, if_neg hn, if_neg hn]
    show f n / ((Real.sqrt n : ℝ) : ℂ) / (n : ℂ) ^ w = f n / (n : ℂ) ^ (w + ((1 / 2 : ℝ) : ℂ))
    rw [sqrt_cast n, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
    ring

theorem LSeries_shift (f : ℕ → ℂ) (w : ℂ) :
    LSeries (fun k => f k / ((Real.sqrt k : ℝ) : ℂ)) w = LSeries f (w + ((1 / 2 : ℝ) : ℂ)) := by
  unfold LSeries
  rw [show LSeries.term (fun k => f k / ((Real.sqrt k : ℝ) : ℂ)) w
      = LSeries.term f (w + ((1 / 2 : ℝ) : ℂ)) from funext (term_shift f w)]

theorem LSeriesSummable_shift (f : ℕ → ℂ) (w : ℂ) :
    LSeriesSummable (fun k => f k / ((Real.sqrt k : ℝ) : ℂ)) w
      ↔ LSeriesSummable f (w + ((1 / 2 : ℝ) : ℂ)) := by
  unfold LSeriesSummable
  rw [show LSeries.term (fun k => f k / ((Real.sqrt k : ℝ) : ℂ)) w
      = LSeries.term f (w + ((1 / 2 : ℝ) : ℂ)) from funext (term_shift f w)]

theorem LSeriesSummable_deltaFn (s : ℂ) : LSeriesSummable LSeries.delta s := by
  unfold LSeriesSummable
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  rw [LSeries.term_delta, if_neg (by simpa using hn)]

theorem coeffC_eq : coeffC = (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℂ) - 1)
    / ((Real.sqrt k : ℝ) : ℂ)) + LSeries.delta := by
  funext k
  simp only [coeffC, Pi.add_apply, vonM_eq]
  first
    | (push_cast; ring)
    | push_cast
    | simp

theorem LSeriesSummable_coeffC {w : ℂ} (hw : 1 / 2 < w.re) : LSeriesSummable coeffC w := by
  have hs : 1 < (w + ((1 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  have hsub : LSeriesSummable (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ) - 1)
      (w + ((1 / 2 : ℝ) : ℂ)) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  rw [coeffC_eq]
  exact ((LSeriesSummable_shift _ w).mpr hsub).add (LSeriesSummable_deltaFn w)

/-- `L(c, w) = L(Λ, w + 1/2) − ζ(w + 1/2) + 1` for `Re w > 1/2`. -/
theorem LSeries_coeffC {w : ℂ} (hw : 1 / 2 < w.re) :
    LSeries coeffC w = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (w + ((1 / 2 : ℝ) : ℂ))
      - riemannZeta (w + ((1 / 2 : ℝ) : ℂ)) + 1 := by
  have hs : 1 < (w + ((1 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h1 : LSeriesSummable 1 (w + ((1 / 2 : ℝ) : ℂ)) := LSeriesSummable_one_iff.mpr hs
  have hsub : LSeriesSummable (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ) - 1)
      (w + ((1 / 2 : ℝ) : ℂ)) := hΛ.sub h1
  rw [coeffC_eq, LSeries_add ((LSeriesSummable_shift _ w).mpr hsub) (LSeriesSummable_deltaFn w),
    LSeries_shift, LSeries_delta]
  have hsplit : LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ) - 1)
      (w + ((1 / 2 : ℝ) : ℂ))
      = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (w + ((1 / 2 : ℝ) : ℂ))
        - LSeries 1 (w + ((1 / 2 : ℝ) : ℂ)) := LSeries_sub hΛ h1
  rw [hsplit, LSeries_one_eq_riemannZeta hs]
  simp

/-- The Mellin transform of the step function. -/
noncomputable def mellinA : ℂ → ℂ := mellin stepA

/-- The continuation `G(s) = (s − 1/2) M(−(s − 1/2)) + ζ(s) − 1`. -/
noncomputable def logDerivG (s : ℂ) : ℂ :=
  (s - ((1 / 2 : ℝ) : ℂ)) * mellinA (-(s - ((1 / 2 : ℝ) : ℂ))) + riemannZeta s - 1

theorem mellinA_eq_integral (w : ℂ) :
    mellinA (-w) = ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffC k) * (t : ℂ) ^ (-(w + 1)) := by
  unfold mellinA mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi zero_le_one) ?_]
  · congr 1
    funext t
    rw [smul_eq_mul, mul_comm, show (-w - 1 : ℂ) = -(w + 1) by ring]
    try rfl
  · intro x hx
    simp only [Set.mem_diff, Set.mem_Ioi, not_lt] at hx
    rw [stepA_zero_of_le_one x hx.1 hx.2, smul_zero]

theorem logDerivG_eq {C : ℝ} (hC : 0 ≤ C) (hB : BlockBound C) {s : ℂ} (hs : 2 < s.re) :
    logDerivG s = - deriv riemannZeta s / riemannZeta s := by
  unfold logDerivG
  set w : ℂ := s - ((1 / 2 : ℝ) : ℂ) with hw
  have hwre : w.re = s.re - 1 / 2 := by
    rw [hw, Complex.sub_re, Complex.ofReal_re]
  have hsw : w + ((1 / 2 : ℝ) : ℂ) = s := by
    rw [hw]
    ring
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, coeffC k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have h := (stepA_isBigO hC hB one_pos).comp_tendsto tendsto_natCast_atTop_atTop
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

theorem isOpen_halfPlaneMinusOne : IsOpen halfPlaneMinusOne := by
  show IsOpen ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s ≠ 1})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne

theorem logDerivG_analytic {C : ℝ} (hC : 0 ≤ C) (hB : BlockBound C) :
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
    · simpa only [neg_neg] using stepA_isBigO hC hB hδpos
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

/-- Step 2: the block bound continues `-ζ'/ζ` to `Re s > 1/2`, `s ≠ 1`. -/
theorem logDerivContinues_of_blockBound {C : ℝ} (hC : 0 ≤ C) (hB : BlockBound C) :
    LogDerivContinues :=
  ⟨logDerivG, logDerivG_analytic hC hB, fun _ hs => logDerivG_eq hC hB hs⟩

/-- **The reduction.** A uniform bound on prime-block deviations implies the Riemann Hypothesis. -/
theorem riemannHypothesis_of_blockBound (h : ∃ C : ℝ, BlockBound C) : RiemannHypothesis := by
  obtain ⟨C, hC⟩ := h
  have hC' : BlockBound (max C 0) := BlockBound_mono C (max C 0) (le_max_left _ _) hC
  exact riemannHypothesis_of_logDerivContinues
    (logDerivContinues_of_blockBound (le_max_right _ _) hC')

/-- The V11 target, now a theorem. -/
theorem blockBoundImpliesRH : BlockBoundImpliesRH :=
  riemannHypothesis_of_blockBound

end AST.LEFM.RH
