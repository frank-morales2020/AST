import AST.LandauZeros
import AST.PsiVonKoch
import AST.PsiPNT

/-!
# AST.LEFM — the prime number theorem with the de la Vallée Poussin error term (Stage 2b)

* **The contour** (`pe_contour`, any `A`): the smoothed Perron integral on `Re s = 2` moves to `Re s = 1 + 1/log x`
  (V29 `vk_shift`), is cut at `T = e^{√log x}` (tail `≤ (1+T)^{−1/2}`), and the rectangle
  `[1 − c₂/√log x, 1 + 1/log x] × [−T, T]` (Mathlib's Cauchy theorem for rectangles) moves it to
  `Re s = 1 − c₂/√log x`. With `|A| ≤ K₁/(σ−1) + K₁` on `σ > 1` and `|A| ≤ K₂ log² T` in the rectangles, the integral is
  `O(x δ⁻¹ e^{−2c'√log x})`.
* **Landau in the region** (`pe_disc`, `pe_A_bounds`): for `f` entire with `|f| ≤ B(1+|z|)²`, `|f(1+r+it)| ≥ b r²` and
  zeros in a de la Vallée Poussin region with a low-zero gap, `landau_with_zeros` (Stage 2a) at the centre
  `1 + c₂/log T + it`, radius `16 c₂/log T`, finds no zero in the quarter disc, so `|f'/f| ≤ K₂ log² T` on
  `|σ − 1| ≤ c₂/log T`, `|t| ≤ T`.
* **`ζ`** with `f = (s − 1)ζ(s)` (`pnt_of_zeroFreeRegion`, `pnt_error`), the weight removed as in V29/Stage 1;
  **`L(s, χ)`, `χ ≠ 1`** with `f = L(s, χ)` (`pntChi_of_region`, `pntChi_error`), the weight removed as in V32.
  The low zeros (`|Im ρ| < 2`) are kept off `Re s = 1` by compactness (`pe_lowZeros`, `lowZerosChi`).

These prove `blueprint_pnt_of_zeroFreeRegion`, `blueprint_pntChi_of_region` (and with Stage 2a the assembled
`blueprint_pnt_error`, `blueprint_pntChi_error`). They give `ψ(x) = x + O(x e^{−c√log x})`; this is not a rung
`θ < 1` (no power saving) and proves nothing about RH.
-/

open Complex MeasureTheory Filter Topology Set Metric
open scoped Interval

namespace AST.LEFM.RH

/-! ### The contour: right line `1 + 1/log x`, rectangle to `1 − c₂/√log x`, height `e^{√log x}` -/

theorem pe_K_bound {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) {s : ℂ} (h1 : 1 / 2 ≤ s.re)
    (h2 : s.re ≤ 2) :
    ‖vkK δ x s‖ ≤ x ^ s.re * (576 * δ ^ (-(1 : ℝ)) * (1 + |s.im|) ^ (-(2 : ℝ))) := by
  unfold vkK
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hP := vkPhi_norm_le hδ hδ1 zero_le_one le_rfl h1 h2
  have e : (-(1 + 1 : ℝ)) = -(2 : ℝ) := by norm_num
  rw [e] at hP
  exact mul_le_mul_of_nonneg_left hP (by positivity)

theorem pe_interval_le {g : ℝ → ℝ} (hg : Integrable g) (h0 : ∀ t, 0 ≤ g t) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in -T..T, g t ≤ ∫ t, g t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral hg (Eventually.of_forall h0)

theorem pe_tail_decay {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ |t|) :
    (1 + |t|) ^ (-(2 : ℝ)) ≤ (1 + T) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have hu : 0 < 1 + |t| := by positivity
  have hsplit : (1 + |t|) ^ (-(2 : ℝ)) = (1 + |t|) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hu]; norm_num
  rw [hsplit]
  have h := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + T) (by linarith : 1 + T ≤ 1 + |t|)
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- `(u² + 1) e^{−c u} ≤ (8/c² + 1) e^{−c u/2}` for `u ≥ 0`. -/
theorem pe_poly_exp {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    (u ^ 2 + 1) * Real.exp (-(c * u)) ≤ (8 / c ^ 2 + 1) * Real.exp (-(c / 2 * u)) := by
  have hy : 0 ≤ c / 2 * u := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hy
  have hE : 1 ≤ Real.exp (c / 2 * u) := Real.one_le_exp hy
  have hu2 : u ^ 2 ≤ 8 / c ^ 2 * Real.exp (c / 2 * u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c * u), sq_nonneg u]
  have hsplit : Real.exp (-(c * u)) = Real.exp (-(c / 2 * u)) * Real.exp (-(c / 2 * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE' : 0 < Real.exp (-(c / 2 * u)) := Real.exp_pos _
  have hkey : u ^ 2 + 1 ≤ (8 / c ^ 2 + 1) * Real.exp (c / 2 * u) := by nlinarith
  have h3 : Real.exp (c / 2 * u) * Real.exp (-(c / 2 * u)) = 1 := by rw [← Real.exp_add]; simp
  calc (u ^ 2 + 1) * Real.exp (-(c * u))
      = ((u ^ 2 + 1) * Real.exp (-(c / 2 * u))) * Real.exp (-(c / 2 * u)) := by rw [hsplit]; ring
    _ ≤ (((8 / c ^ 2 + 1) * Real.exp (c / 2 * u)) * Real.exp (-(c / 2 * u))) * Real.exp (-(c / 2 * u)) := by
        gcongr
    _ = (8 / c ^ 2 + 1) * Real.exp (-(c / 2 * u)) := by rw [mul_assoc (8 / c ^ 2 + 1), h3, mul_one]

set_option maxHeartbeats 4000000 in
/-- **The contour.** `A` holomorphic with `‖A‖ ≤ K₁/(σ − 1) + K₁` on `1 < σ ≤ 2`, and on the rectangles
`1 − c₂/log T ≤ σ ≤ 2`, `|t| ≤ T` with `‖A‖ ≤ K₂ log² T`. Then the smoothed integral is
`O(x δ⁻¹ e^{−2c'√log x})`: shift `Re s = 2 → 1 + 1/log x`, cut at `T = e^{√log x}`, rectangle to `1 − c₂/√log x`. -/
theorem pe_contour (A : ℂ → ℂ) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hA1 : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → DifferentiableAt ℂ A s ∧ ‖A s‖ ≤ K₁ / (s.re - 1) + K₁)
    {c₂ K₂ T0 : ℝ} (hc₂ : 0 < c₂) (hK₂ : 0 ≤ K₂)
    (hA2 : ∀ T : ℝ, T0 ≤ T → ∀ s : ℂ, 1 - c₂ / Real.log T ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      DifferentiableAt ℂ A s ∧ ‖A s‖ ≤ K₂ * Real.log T ^ 2) :
    ∃ c' C x0 : ℝ, 0 < c' ∧ 0 ≤ C ∧ 1 ≤ x0 ∧ ∀ x δ : ℝ, x0 ≤ x → 0 < δ → δ ≤ 1 →
      ‖∫ t : ℝ, vkK δ x (vkLine 2 t) * A (vkLine 2 t)‖ ≤
        C * x * δ ^ (-(1 : ℝ)) * Real.exp (-(2 * c' * Real.sqrt (Real.log x))) := by
  set c₃ : ℝ := min c₂ (1 / 2) with hc₃
  have hc₃0 : 0 < c₃ := lt_min hc₂ (by norm_num)
  have hc₃2 : c₃ ≤ c₂ := min_le_left _ _
  have hc₃h : c₃ ≤ 1 / 2 := min_le_right _ _
  have hJ2int : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ))) := by
    simpa using vk_dom_integrable (r := 2) (by norm_num) 1
  have hJ32int : Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    simpa using vk_dom_integrable (r := 3 / 2) (by norm_num) 1
  set J2 : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) with hJ2def
  set J32 : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) with hJ32def
  have hJ2 : 0 ≤ J2 := integral_nonneg fun t => by positivity
  have hJ32 : 0 ≤ J32 := integral_nonneg fun t => by positivity
  set Ctot : ℝ := 576 * (K₂ * J2 + 2 * (Real.exp 1 * K₂ * (1 + c₂)) + Real.exp 1 * K₁ * J32) with hCtot
  have hCtot0 : 0 ≤ Ctot := by positivity
  set m : ℝ := max T0 1 with hmdef
  have hm1 : 1 ≤ m := le_max_right _ _
  set Lmin : ℝ := 1 + Real.log m ^ 2 + 4 * c₂ ^ 2 with hLmin
  refine ⟨c₃ / 4, Ctot * (8 / c₃ ^ 2 + 1), Real.exp Lmin, by positivity, by positivity,
    Real.one_le_exp (by positivity), ?_⟩
  intro x δ hx hδ hδ1
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hLdef
  have hLmin' : Lmin ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hx0]; exact hx
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hL1 : 1 ≤ L := by nlinarith [sq_nonneg (Real.log m), sq_nonneg c₂]
  have hL0 : 0 < L := by linarith
  set u : ℝ := Real.sqrt L with hudef
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have huL : u ^ 2 = L := Real.sq_sqrt (by linarith)
  have hu1 : 1 ≤ u := by nlinarith
  have hupos : 0 < u := by linarith
  have hu2c : 2 * c₂ ≤ u := by nlinarith
  have hum : Real.log m ≤ u := by nlinarith
  set T : ℝ := Real.exp u with hTdef
  have hlogT : Real.log T = u := Real.log_exp u
  have hT0 : T0 ≤ T := by
    have h1 : m ≤ T := by
      rw [hTdef, ← Real.exp_log (by linarith : (0 : ℝ) < m)]; exact Real.exp_le_exp.mpr hum
    exact le_trans (le_max_left _ _) h1
  have hT1 : 1 ≤ T := Real.one_le_exp hu0
  have hTpos : 0 < T := by linarith
  set a : ℝ := 1 + 1 / L with hadef
  set σ₁ : ℝ := 1 - c₂ / u with hσdef
  have hinvL : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
  have hinvL0 : 0 < 1 / L := by positivity
  have hcu : c₂ / u ≤ 1 / 2 := by rw [div_le_iff₀ hupos]; linarith
  have hcu0 : 0 < c₂ / u := by positivity
  have ha1 : 1 < a := by linarith
  have ha2 : a ≤ 2 := by linarith
  have hσa : σ₁ ≤ a := by linarith
  have hσh : 1 / 2 ≤ σ₁ := by linarith
  have haσ : a - σ₁ ≤ 1 + c₂ := by
    have : c₂ / u ≤ c₂ := div_le_self hc₂.le hu1
    linarith
  -- powers of x
  have hxa : x ^ a = Real.exp 1 * x := by
    rw [Real.rpow_def_of_pos hx0, ← hLdef, hadef, mul_add, mul_one, mul_one_div_cancel hL0.ne', Real.exp_add,
      hLdef, Real.exp_log hx0, mul_comm]
  have hxσ : x ^ σ₁ = x * Real.exp (-(c₂ * u)) := by
    rw [Real.rpow_def_of_pos hx0, ← hLdef, hσdef, ← Real.exp_log hx0, ← Real.exp_add, ← hLdef]
    congr 1
    rw [← huL]; field_simp; ring
  have hxle : ∀ σ : ℝ, σ ≤ a → x ^ σ ≤ Real.exp 1 * x := fun σ hσ =>
    hxa ▸ Real.rpow_le_rpow_of_exponent_le hx1 hσ
  set f : ℂ → ℂ := fun s => vkK δ x s * A s with hfdef
  have hfd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s → DifferentiableAt ℂ f s := by
    intro s hs hA
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hx0.ne'))
    have h2 := vkPhi_differentiableAt hδ (s := s) hs
    exact (h1.mul h2).mul hA
  -- the strip `a ≤ σ ≤ 2`
  have hAstrip : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 → ‖A s‖ ≤ K₁ * L + K₁ := by
    intro s h1 h2
    have hb := (hA1 s (by linarith) h2).2
    have hpos : 0 < s.re - 1 := by linarith
    have hK : K₁ / (s.re - 1) ≤ K₁ * L := by
      rw [div_le_iff₀ hpos]
      have : 1 ≤ L * (s.re - 1) := by
        have := mul_le_mul_of_nonneg_left (show 1 / L ≤ s.re - 1 by linarith) hL0.le
        rwa [mul_one_div_cancel hL0.ne'] at this
      nlinarith
    linarith
  have hstrip : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 →
      ‖f s‖ ≤ (x ^ (2 : ℝ) * 576 * δ ^ (-(1 : ℝ)) * (K₁ * L + K₁)) * (1 + |s.im|) ^ (-(2 : ℝ)) := by
    intro s h1 h2
    have hK := pe_K_bound hδ hδ1 hx0 (s := s) (by linarith) h2
    have hx2 : x ^ s.re ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 h2
    simp only [hfdef, norm_mul]
    calc ‖vkK δ x s‖ * ‖A s‖
        ≤ (x ^ s.re * (576 * δ ^ (-(1 : ℝ)) * (1 + |s.im|) ^ (-(2 : ℝ)))) * (K₁ * L + K₁) :=
          mul_le_mul hK (hAstrip s h1 h2) (norm_nonneg _) (by positivity)
      _ ≤ (x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |s.im|) ^ (-(2 : ℝ)))) * (K₁ * L + K₁) := by
          gcongr
      _ = _ := by ring
  have hfdOn : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ 2} := fun s hs =>
    (hfd s (by linarith [hs.1]) (hA1 s (by linarith [hs.1]) hs.2).1).differentiableWithinAt
  have hshift := vk_shift f (a := a) (b := 2) ha2 (r := 2) (by norm_num) hfdOn hstrip
  show ‖∫ t : ℝ, f (vkLine 2 t)‖ ≤ _
  rw [← hshift]
  -- the line `Re s = a`
  set F : ℝ → ℂ := fun t => f (vkLine a t) with hFdef
  set Pa : ℝ := Real.exp 1 * x * 576 * δ ^ (-(1 : ℝ)) * (K₁ * L + K₁) with hPa
  have hline : ∀ t : ℝ, ‖F t‖ ≤ Pa * (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t
    have h := hstrip (vkLine a t) (by rw [vkLine_re]) (by rw [vkLine_re]; exact ha2)
    have hK := pe_K_bound hδ hδ1 hx0 (s := vkLine a t) (by rw [vkLine_re]; linarith) (by rw [vkLine_re]; exact ha2)
    rw [vkLine_re, vkLine_im, hxa] at hK
    have hA := hAstrip (vkLine a t) (by rw [vkLine_re]) (by rw [vkLine_re]; exact ha2)
    simp only [hFdef, hfdef, norm_mul]
    calc ‖vkK δ x (vkLine a t)‖ * ‖A (vkLine a t)‖
        ≤ (Real.exp 1 * x * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)))) * (K₁ * L + K₁) :=
          mul_le_mul hK hA (norm_nonneg _) (by positivity)
      _ = _ := by rw [hPa]; ring
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]; intro t
    have hre : 1 < (vkLine a t).re := by rw [vkLine_re]; exact ha1
    exact ((hfd _ (by linarith) (hA1 _ hre (by rw [vkLine_re]; exact ha2)).1).continuousAt).comp
      (vkLine_continuous a).continuousAt
  have hFint : Integrable F :=
    (hJ2int.const_mul Pa).mono' hFc.aestronglyMeasurable (Eventually.of_forall hline)
  have hS : MeasurableSet (Ioc (-T) T) := measurableSet_Ioc
  have hsplit := integral_add_compl hS hFint
  have hIoc : ∫ t in Ioc (-T) T, F t = ∫ t in (-T)..T, F t :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  -- the tail `|t| ≥ T`
  set g : ℝ → ℝ := fun t => Pa * (1 + T) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) with hgdef
  have hgint : Integrable g := hJ32int.const_mul _
  have hPa0 : 0 ≤ Pa := by positivity
  have htail : ‖∫ t in (Ioc (-T) T)ᶜ, F t‖ ≤ Pa * (1 + T) ^ (-(1 / 2 : ℝ)) * J32 := by
    have h1 : ‖∫ t in (Ioc (-T) T)ᶜ, F t‖ ≤ ∫ t in (Ioc (-T) T)ᶜ, g t := by
      refine norm_integral_le_of_norm_le hgint.integrableOn ((ae_restrict_iff' hS.compl).mpr
        (Eventually.of_forall fun t ht => ?_))
      have hT' : T ≤ |t| := by
        simp only [mem_compl_iff, mem_Ioc, not_and, not_le] at ht
        by_cases h : -T < t
        · have := ht h; rw [abs_of_pos (by linarith)]; linarith
        · push Not at h; rw [abs_of_neg (by linarith)]; linarith
      calc ‖F t‖ ≤ Pa * (1 + |t|) ^ (-(2 : ℝ)) := hline t
        _ ≤ Pa * ((1 + T) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (pe_tail_decay hTpos.le hT') hPa0
        _ = g t := by rw [hgdef]; ring
    have h2 : ∫ t in (Ioc (-T) T)ᶜ, g t ≤ ∫ t, g t :=
      setIntegral_le_integral hgint (Eventually.of_forall fun t => by positivity)
    have h3 : ∫ t, g t = Pa * (1 + T) ^ (-(1 / 2 : ℝ)) * J32 := by
      rw [hgdef, integral_const_mul]
    linarith
  -- the rectangle
  set z : ℂ := (σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I with hzdef
  set w : ℂ := (a : ℂ) + (T : ℂ) * I with hwdef
  have hzre : z.re = σ₁ := by simp [hzdef]
  have hzim : z.im = -T := by simp [hzdef]
  have hwre : w.re = a := by simp [hwdef]
  have hwim : w.im = T := by simp [hwdef]
  have hrect : DifferentiableOn ℂ f (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [hzre, hzim, hwre, hwim, uIcc_of_le hσa, uIcc_of_le (by linarith)]
    intro s hs
    rw [mem_reProdIm] at hs
    have hre1 : 1 - c₂ / Real.log T ≤ s.re := by rw [hlogT]; exact hs.1.1
    have him : |s.im| ≤ T := abs_le.mpr hs.2
    exact (hfd s (by linarith [hs.1.1]) (hA2 T hT0 s hre1 (by linarith [hs.1.2]) him).1).differentiableWithinAt
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hrect
  rw [hzre, hzim, hwre, hwim] at H
  simp only [smul_eq_mul] at H
  set Hb : ℂ := ∫ y : ℝ in σ₁..a, f (↑y + ↑(-T) * I) with hHb
  set Ht : ℂ := ∫ y : ℝ in σ₁..a, f (↑y + ↑T * I) with hHt
  set Vs : ℂ := ∫ y : ℝ in (-T)..T, f (↑σ₁ + ↑y * I) with hVs
  have hVa : (∫ t in (-T)..T, F t) = ∫ y : ℝ in (-T)..T, f (↑a + ↑y * I) := rfl
  have hkey : I * ((∫ t in (-T)..T, F t) - Vs) = Ht - Hb := by rw [hVa]; linear_combination H
  have hdiff : ‖(∫ t in (-T)..T, F t) - Vs‖ = ‖Ht - Hb‖ := by
    rw [← hkey, norm_mul, Complex.norm_I, one_mul]
  -- the pieces
  have hKT : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ a → |s.im| ≤ T → ‖A s‖ ≤ K₂ * u ^ 2 := by
    intro s h1 h2 h3
    have := (hA2 T hT0 s (by rw [hlogT]; exact h1) (by linarith) h3).2
    rwa [hlogT] at this
  set E : ℝ := Real.exp (-(c₃ * u)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hEc : Real.exp (-(c₂ * u)) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
  have hEh : (1 + T) ^ (-(1 / 2 : ℝ)) ≤ E := by
    have h1 : (1 + T) ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hTpos (by linarith) (by norm_num)
    have h2 : T ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2) * u) := by
      rw [hTdef, ← Real.exp_mul]; ring_nf
    rw [h2] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
  set D : ℝ := x * δ ^ (-(1 : ℝ)) with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hP2 : (1 + T) ^ (-(2 : ℝ)) ≤ (1 + T) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hu2 : u ^ 2 ≤ u ^ 2 + 1 := by linarith
  -- left side
  have hVsb : ‖Vs‖ ≤ 576 * K₂ * J2 * (D * ((u ^ 2 + 1) * E)) := by
    have hpt : ∀ y : ℝ, |y| ≤ T → ‖f (↑σ₁ + ↑y * I)‖ ≤
        (x * Real.exp (-(c₂ * u)) * 576 * δ ^ (-(1 : ℝ)) * (K₂ * u ^ 2)) * (1 + |y|) ^ (-(2 : ℝ)) := by
      intro y hy
      have hre : (↑σ₁ + ↑y * I : ℂ).re = σ₁ := by simp
      have him : (↑σ₁ + ↑y * I : ℂ).im = y := by simp
      have hK := pe_K_bound hδ hδ1 hx0 (s := ↑σ₁ + ↑y * I) (by rw [hre]; exact hσh) (by rw [hre]; linarith)
      rw [hre, him, hxσ] at hK
      have hA := hKT (↑σ₁ + ↑y * I) (by rw [hre]) (by rw [hre]; exact hσa) (by rw [him]; exact hy)
      simp only [hfdef, norm_mul]
      calc ‖vkK δ x (↑σ₁ + ↑y * I)‖ * ‖A (↑σ₁ + ↑y * I)‖
          ≤ (x * Real.exp (-(c₂ * u)) * (576 * δ ^ (-(1 : ℝ)) * (1 + |y|) ^ (-(2 : ℝ)))) * (K₂ * u ^ 2) :=
            mul_le_mul hK hA (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h1 : ‖Vs‖ ≤ ∫ y in (-T)..T,
        (x * Real.exp (-(c₂ * u)) * 576 * δ ^ (-(1 : ℝ)) * (K₂ * u ^ 2)) * (1 + |y|) ^ (-(2 : ℝ)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Eventually.of_forall fun y hy => ?_)
        ((hJ2int.const_mul _).intervalIntegrable)
      exact hpt y (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
    have h2 := pe_interval_le (hJ2int.const_mul (x * Real.exp (-(c₂ * u)) * 576 * δ ^ (-(1 : ℝ)) * (K₂ * u ^ 2)))
      (fun t => by positivity) hTpos.le
    rw [integral_const_mul] at h2
    have h3 : x * Real.exp (-(c₂ * u)) * 576 * δ ^ (-(1 : ℝ)) * (K₂ * u ^ 2) * J2 ≤
        576 * K₂ * J2 * (D * ((u ^ 2 + 1) * E)) := by
      have : x * Real.exp (-(c₂ * u)) * 576 * δ ^ (-(1 : ℝ)) * (K₂ * u ^ 2) * J2 =
          576 * K₂ * J2 * (D * (u ^ 2 * Real.exp (-(c₂ * u)))) := by rw [hDdef]; ring
      rw [this]
      gcongr
    linarith
  -- horizontal sides
  have hhor : ∀ y0 : ℝ, |y0| = T → ‖∫ y : ℝ in σ₁..a, f (↑y + ↑y0 * I)‖ ≤
      576 * (Real.exp 1 * K₂ * (1 + c₂)) * (D * ((u ^ 2 + 1) * E)) := by
    intro y0 hy0
    have hpt : ∀ y ∈ Ι σ₁ a, ‖f (↑y + ↑y0 * I)‖ ≤
        Real.exp 1 * x * 576 * δ ^ (-(1 : ℝ)) * (1 + T) ^ (-(2 : ℝ)) * (K₂ * u ^ 2) := by
      intro y hy
      rw [uIoc_of_le hσa] at hy
      have hre : (↑y + ↑y0 * I : ℂ).re = y := by simp
      have him : (↑y + ↑y0 * I : ℂ).im = y0 := by simp
      have hK := pe_K_bound hδ hδ1 hx0 (s := ↑y + ↑y0 * I) (by rw [hre]; linarith [hy.1])
        (by rw [hre]; linarith [hy.2])
      rw [hre, him, hy0] at hK
      have hA := hKT (↑y + ↑y0 * I) (by rw [hre]; exact hy.1.le) (by rw [hre]; exact hy.2)
        (by rw [him, hy0])
      have hxy := hxle y hy.2
      simp only [hfdef, norm_mul]
      calc ‖vkK δ x (↑y + ↑y0 * I)‖ * ‖A (↑y + ↑y0 * I)‖
          ≤ (x ^ y * (576 * δ ^ (-(1 : ℝ)) * (1 + T) ^ (-(2 : ℝ)))) * (K₂ * u ^ 2) :=
            mul_le_mul hK hA (norm_nonneg _) (by positivity)
        _ ≤ (Real.exp 1 * x * (576 * δ ^ (-(1 : ℝ)) * (1 + T) ^ (-(2 : ℝ)))) * (K₂ * u ^ 2) := by gcongr
        _ = _ := by ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (by linarith)] at h1
    refine h1.trans ?_
    have : Real.exp 1 * x * 576 * δ ^ (-(1 : ℝ)) * (1 + T) ^ (-(2 : ℝ)) * (K₂ * u ^ 2) * (a - σ₁) =
        576 * (Real.exp 1 * K₂) * (D * (u ^ 2 * (1 + T) ^ (-(2 : ℝ)) * (a - σ₁))) := by rw [hDdef]; ring
    rw [this]
    have h2 : u ^ 2 * (1 + T) ^ (-(2 : ℝ)) * (a - σ₁) ≤ (1 + c₂) * ((u ^ 2 + 1) * E) := by
      have h3 : (1 + T) ^ (-(2 : ℝ)) ≤ E := hP2.trans hEh
      have h4 : 0 ≤ a - σ₁ := by linarith
      calc u ^ 2 * (1 + T) ^ (-(2 : ℝ)) * (a - σ₁) ≤ (u ^ 2 + 1) * E * (1 + c₂) := by gcongr
        _ = _ := by ring
    calc 576 * (Real.exp 1 * K₂) * (D * (u ^ 2 * (1 + T) ^ (-(2 : ℝ)) * (a - σ₁)))
        ≤ 576 * (Real.exp 1 * K₂) * (D * ((1 + c₂) * ((u ^ 2 + 1) * E))) := by gcongr
      _ = _ := by ring
  have hHt' := hhor T (abs_of_pos hTpos)
  have hHb' := hhor (-T) (by rw [abs_neg, abs_of_pos hTpos])
  have htail' : Pa * (1 + T) ^ (-(1 / 2 : ℝ)) * J32 ≤ 576 * Real.exp 1 * K₁ * J32 * (D * ((u ^ 2 + 1) * E)) := by
    have : Pa * (1 + T) ^ (-(1 / 2 : ℝ)) * J32 =
        576 * Real.exp 1 * K₁ * J32 * (D * ((u ^ 2 + 1) * (1 + T) ^ (-(1 / 2 : ℝ)))) := by
      rw [hPa, hDdef, ← huL]; ring
    rw [this]; gcongr
  -- assemble
  have hsum : ‖∫ t, F t‖ ≤ Ctot * (D * ((u ^ 2 + 1) * E)) := by
    rw [← hsplit, hIoc]
    have h1 : ‖∫ t in (-T)..T, F t‖ ≤ ‖Vs‖ + ‖Ht - Hb‖ := by
      have := norm_sub_norm_le (∫ t in (-T)..T, F t) Vs
      linarith [hdiff]
    have h2 : ‖Ht - Hb‖ ≤ ‖Ht‖ + ‖Hb‖ := norm_sub_le _ _
    have h3 := norm_add_le (∫ t in (-T)..T, F t) (∫ t in (Ioc (-T) T)ᶜ, F t)
    have hX : 0 ≤ D * ((u ^ 2 + 1) * E) := by positivity
    rw [hCtot]
    nlinarith
  have hpe := pe_poly_exp hc₃0 hu0
  have hfin : Real.exp (-(c₃ / 2 * u)) = Real.exp (-(2 * (c₃ / 4) * Real.sqrt (Real.log x))) := by
    congr 1; rw [← hLdef, ← hudef]; ring
  calc ‖∫ t, F t‖ ≤ Ctot * (D * ((u ^ 2 + 1) * E)) := hsum
    _ ≤ Ctot * (D * ((8 / c₃ ^ 2 + 1) * Real.exp (-(c₃ / 2 * u)))) := by gcongr
    _ = Ctot * (8 / c₃ ^ 2 + 1) * x * δ ^ (-(1 : ℝ)) * Real.exp (-(2 * (c₃ / 4) * Real.sqrt (Real.log x))) := by
        rw [← hfin, hDdef]; ring

/-! ### Zeros of a continuous `f` with `f ≠ 0` on `Re s ≥ 1`: none near `Re s = 1` for `|Im s| < 2` -/

theorem pe_lowZeros (f : ℂ → ℂ) (hf : Continuous f) (h1 : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℂ, f ρ = 0 → |ρ.im| < 2 → ρ.re ≤ 1 - δ := by
  set K : Set ℂ := Icc (1 : ℝ) 1 ×ℂ Icc (-2 : ℝ) 2 with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hU : IsOpen {s : ℂ | f s ≠ 0} := isOpen_ne_fun hf continuous_const
  have hKU : K ⊆ {s : ℂ | f s ≠ 0} := by
    intro s hs
    rw [hK, mem_reProdIm] at hs
    exact h1 s hs.1.1
  obtain ⟨ε, hε, hsub⟩ := hKc.exists_thickening_subset_open hU hKU
  refine ⟨ε / 2, by positivity, fun ρ hρ him => ?_⟩
  by_contra hcon
  push Not at hcon
  have hlt : ρ.re < 1 := by
    by_contra h; push Not at h; exact h1 ρ h hρ
  set p : ℂ := (1 : ℂ) + (ρ.im : ℂ) * I with hp
  have hpK : p ∈ K := by
    rw [hK, mem_reProdIm]
    refine ⟨by simp [hp], ?_⟩
    have : p.im = ρ.im := by simp [hp]
    rw [this]; exact ⟨by linarith [neg_abs_le ρ.im], by linarith [le_abs_self ρ.im]⟩
  have hd : dist ρ p < ε := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have hre : (ρ - p).re = ρ.re - 1 := by simp [hp]
    have hime : (ρ - p).im = 0 := by simp [hp]
    rw [hre, hime, abs_zero, add_zero, abs_of_neg (by linarith)]
    linarith
  have hmem : ρ ∈ thickening ε K := Metric.mem_thickening_iff.mpr ⟨p, hpK, hd⟩
  exact hsub hmem hρ

/-! ### Norms of Dirichlet series -/

theorem pe_norm_LSeries_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) {s : ℂ}
    (hs : 1 < s.re) : ‖LSeries a s‖ ≤ ReLD (s.re : ℂ) := by
  set v : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) with hv
  have hsr : 1 < ((s.re : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hs
  have hb : ∀ n, ‖LSeries.term a s n‖ ≤ (LSeries.term v (s.re : ℂ) n).re := by
    intro n
    have h2 : ‖LSeries.term a s n‖ ≤ ‖LSeries.term v s n‖ :=
      LSeries.norm_term_le s (by
        rw [hv]; simp only [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; exact ha n)
    have h3 : ‖LSeries.term v s n‖ = ‖LSeries.term v (s.re : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, Complex.ofReal_re]
    obtain ⟨him, hre⟩ := term_vonMangoldt_real s.re n
    rw [← hv] at him hre
    have h4 : ‖LSeries.term v (s.re : ℂ) n‖ = (LSeries.term v (s.re : ℂ) n).re := by
      rw [← Complex.re_add_im (LSeries.term v (s.re : ℂ) n), him]
      simpa using hre
    linarith
  have hR := summable_vonMangoldt_re hsr
  have hsum : Summable (fun n => ‖LSeries.term a s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hR.summable
  unfold LSeries ReLD
  calc ‖∑' n, LSeries.term a s n‖ ≤ ∑' n, ‖LSeries.term a s n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n, (LSeries.term v (s.re : ℂ) n).re := hsum.tsum_le_tsum hb hR.summable
    _ = _ := hR.tsum_eq

theorem pe_norm_LSeries_le_zeta {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have hsr : 1 < ((s.re : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hs
  have h1 : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) := LSeriesSummable_one_iff.mpr hsr
  have hreal : ∀ n, ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) n‖ =
      (LSeries.term (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn]
      have e : ((n : ℂ) ^ ((s.re : ℝ) : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
      rw [e, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real, Complex.ofReal_re,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb : ∀ n, ‖LSeries.term f s n‖ ≤ ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) n‖ := by
    intro n
    have e : ‖LSeries.term f s n‖ = ‖LSeries.term f (s.re : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, Complex.ofReal_re]
    rw [e]
    exact LSeries.norm_term_le _ (by rw [norm_one]; exact hf n)
  have h2 : Summable (fun n => ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) n‖) := summable_norm_iff.mpr h1
  have hsum : Summable (fun n => ‖LSeries.term f s n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb h2
  have hre : HasSum (fun n => (LSeries.term (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) n).re)
      (LSeries (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ)).re := Complex.hasSum_re h1.hasSum
  have hz : LSeries (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) = riemannZeta (s.re : ℂ) := LSeries_one_eq_riemannZeta hsr
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n, ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) n‖ := hsum.tsum_le_tsum hb h2
    _ = (LSeries (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ)).re := by
        rw [show (fun n => ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) n‖) =
          fun n => (LSeries.term (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ) n).re from funext hreal]
        exact hre.tsum_eq
    _ ≤ ‖LSeries (fun _ : ℕ => (1 : ℂ)) (s.re : ℂ)‖ := Complex.re_le_norm _
    _ = _ := by rw [hz]

/-- `‖ζ(σ)‖ ≤ C/(σ − 1)` on `1 < σ ≤ 2` (`(s − 1)ζ(s)` is continuous on `[1, 2]`). -/
theorem pe_zeta_real_le : ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ‖riemannZeta (σ : ℂ)‖ ≤ C / (σ - 1) := by
  have hc : ContinuousOn (fun σ : ℝ => vkZ (σ : ℂ)) (Icc 1 2) :=
    (vkZ_differentiable.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 1, by positivity, fun σ h1 h2 => ?_⟩
  have hne : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpos : 0 < σ - 1 := by linarith
  have hb := hM σ ⟨h1.le, h2⟩
  rw [vkZ_eq hne, norm_mul] at hb
  have hn : ‖(σ : ℂ) - 1‖ = σ - 1 := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos]
  rw [hn] at hb
  rw [le_div_iff₀ hpos, mul_comm]
  exact hb.trans (le_max_left _ _)

/-- `1 ≤ ‖ζ(σ)‖ ‖L(s)‖` whenever `L(s) · Σ g(n) n^{−s} = 1` with `‖g‖ ≤ 1`. -/
theorem pe_lower_of_mul {a : ℂ} {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re)
    (h : a * LSeries g s = 1) : 1 ≤ ‖riemannZeta (s.re : ℂ)‖ * ‖a‖ := by
  have hb := pe_norm_LSeries_le_zeta hg hs
  have hn : ‖a‖ * ‖LSeries g s‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg a, norm_nonneg (LSeries g s)]

theorem pe_one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

/-- **Landau's lemma in the region.** `f` entire, `|f| ≤ B(1 + |z|)²` on `Re z > 1/2`, `|f(1 + r + it)| ≥ b r²`, and the
zeros of `f` obey a de la Vallée Poussin region plus a low-zero gap. Then on `1 − c₂/log T ≤ σ ≤ 1 + c₂/log T`,
`|t| ≤ T`: `f ≠ 0` and `|f'/f| ≤ K₂ log² T` (Landau with zeros at the centre `1 + c₂/log T + it`, radius
`16 c₂/log T`: no zero in the quarter disc). -/
theorem pe_disc (f : ℂ → ℂ) (hf : Differentiable ℂ f) {B b c δ : ℝ} (hB : 0 < B) (hb : 0 < b) (hc : 0 < c)
    (hδ : 0 < δ)
    (hgrow : ∀ z : ℂ, 1 / 2 < z.re → ‖f z‖ ≤ B * (1 + ‖z‖) ^ 2)
    (hlow : ∀ r t : ℝ, 0 < r → r ≤ 1 → b * r ^ 2 ≤ ‖f (((1 + r : ℝ) : ℂ) + (t : ℂ) * I)‖)
    (hzero : ∀ ρ : ℂ, f ρ = 0 → (|ρ.im| < 2 → ρ.re ≤ 1 - δ) ∧
      (2 ≤ |ρ.im| → ρ.re ≤ 1 - c / Real.log |ρ.im|)) :
    ∃ c₂ K₂ : ℝ, 0 < c₂ ∧ 0 ≤ K₂ ∧ ∀ T : ℝ, 3 ≤ T → ∀ s : ℂ, 1 - c₂ / Real.log T ≤ s.re →
      s.re ≤ 1 + c₂ / Real.log T → |s.im| ≤ T → f s ≠ 0 ∧ ‖deriv f s / f s‖ ≤ K₂ * Real.log T ^ 2 := by
  set c₂ : ℝ := min (c / 8) (min (δ / 4) (1 / 32)) with hc₂
  have hc₂0 : 0 < c₂ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hc₂c : c₂ ≤ c / 8 := min_le_left _ _
  have hc₂δ : c₂ ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₂s : c₂ ≤ 1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  set Mc : ℝ := max 1 (Real.log (25 * B / (b * c₂ ^ 2))) with hMc
  have hMc1 : 1 ≤ Mc := le_max_left _ _
  refine ⟨c₂, 6 * (Mc + 4) / c₂, hc₂0, by positivity, fun T hT s hs1 hs2 hsT => ?_⟩
  set ℓ : ℝ := Real.log T with hℓ
  have hℓ1 : 1 ≤ ℓ := pe_one_le_log hT
  have hℓ0 : 0 < ℓ := by linarith
  have hTpos : 0 < T := by linarith
  have hℓT : ℓ ≤ T := by have := Real.log_le_sub_one_of_pos hTpos; linarith
  set r : ℝ := c₂ / ℓ with hr
  have hr0 : 0 < r := by positivity
  have hrc : r ≤ c₂ := div_le_self hc₂0.le hℓ1
  have hr1 : r ≤ 1 / 32 := hrc.trans hc₂s
  set z0 : ℂ := ((1 + r : ℝ) : ℂ) + (s.im : ℂ) * I with hz0
  have hz0re : z0.re = 1 + r := by simp [hz0]
  have hz0im : z0.im = s.im := by simp [hz0]
  set R : ℝ := 16 * r with hR
  have hR0 : 0 < R := by positivity
  have hcoord : ∀ u : ℂ, ‖u - z0‖ ≤ R → |u.re - (1 + r)| ≤ R ∧ |u.im - s.im| ≤ R := by
    intro u hu
    have h1 := Complex.abs_re_le_norm (u - z0)
    have h2 := Complex.abs_im_le_norm (u - z0)
    rw [sub_re, hz0re] at h1; rw [sub_im, hz0im] at h2
    exact ⟨h1.trans hu, h2.trans hu⟩
  have hR4 : R / 4 = 4 * r := by rw [hR]; ring
  have hzf : ∀ u ∈ closedBall z0 (R / 4), f u ≠ 0 := by
    intro u hu hfu
    rw [mem_closedBall, dist_eq_norm, hR4] at hu
    have h1' := abs_le.mp ((Complex.abs_re_le_norm (u - z0)).trans hu)
    rw [sub_re, hz0re] at h1'
    have hure : 1 - 3 * r ≤ u.re := by linarith [h1'.1]
    have h2' := (Complex.abs_im_le_norm (u - z0)).trans hu
    rw [sub_im, hz0im] at h2'
    have huim : |u.im| ≤ T + 1 := by
      have := abs_sub_abs_le_abs_sub u.im s.im
      linarith
    obtain ⟨hlo, hhi⟩ := hzero u hfu
    by_cases hlt : |u.im| < 2
    · have := hlo hlt
      linarith
    · push Not at hlt
      have hb' := hhi hlt
      have hlogpos : 0 < Real.log |u.im| := Real.log_pos (by linarith)
      have hlog2 : Real.log |u.im| ≤ 2 * ℓ := by
        have hT2 : |u.im| ≤ T ^ 2 := by nlinarith
        calc Real.log |u.im| ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hT2
          _ = 2 * ℓ := by rw [Real.log_pow]; push_cast; ring
      have hq : c / (2 * ℓ) ≤ c / Real.log |u.im| := div_le_div_of_nonneg_left hc.le hlogpos hlog2
      have hq2 : 4 * r ≤ c / (2 * ℓ) := by
        rw [hr, le_div_iff₀ (by positivity)]
        have : 4 * (c₂ / ℓ) * (2 * ℓ) = 8 * c₂ := by field_simp; ring
        rw [this]; linarith
      linarith
  set M : ℝ := Mc + 4 * ℓ with hM
  have hM0 : 0 < M := by positivity
  have hfz0 : b * r ^ 2 ≤ ‖f z0‖ := hlow r s.im hr0 (by linarith)
  have hexpM : Real.exp M = Real.exp Mc * T ^ 4 := by
    rw [hM, Real.exp_add, show (4 : ℝ) * ℓ = ((4 : ℕ) : ℝ) * ℓ by norm_num, Real.exp_natCast_mul, hℓ,
      Real.exp_log hTpos]
  have hQ : 0 < 25 * B / (b * c₂ ^ 2) := by positivity
  have hexpMc : 25 * B / (b * c₂ ^ 2) ≤ Real.exp Mc := by
    rw [← Real.exp_log hQ]; exact Real.exp_le_exp.mpr (le_max_right _ _)
  have hkey : 25 * B * T ^ 2 ≤ Real.exp M * ‖f z0‖ := by
    have h1 : (25 * B / (b * c₂ ^ 2)) * T ^ 4 * (b * r ^ 2) = 25 * B * T ^ 4 / ℓ ^ 2 := by
      rw [hr]; field_simp
    have h2 : 25 * B * T ^ 2 ≤ 25 * B * T ^ 4 / ℓ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : ℓ ^ 2 ≤ T ^ 2 := by gcongr
      have hT2 : 0 ≤ 25 * B * T ^ 2 := by positivity
      nlinarith
    calc 25 * B * T ^ 2 ≤ (25 * B / (b * c₂ ^ 2)) * T ^ 4 * (b * r ^ 2) := by rw [h1]; exact h2
      _ ≤ Real.exp Mc * T ^ 4 * ‖f z0‖ := by gcongr
      _ = Real.exp M * ‖f z0‖ := by rw [hexpM]
  have hbound : ∀ z ∈ closedBall z0 R, ‖f z‖ ≤ Real.exp M * ‖f z0‖ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    obtain ⟨h1, h2⟩ := hcoord z hz
    have h1' := abs_le.mp h1
    have hzre : 1 / 2 < z.re := by rw [hR] at h1'; linarith [h1'.1]
    have hznorm : 1 + ‖z‖ ≤ 5 * T := by
      have hn := Complex.norm_le_abs_re_add_abs_im z
      have hre' : |z.re| ≤ 2 := by
        rw [abs_le]; rw [hR] at h1'; constructor <;> linarith [h1'.1, h1'.2]
      have him' : |z.im| ≤ T + 1 := by
        have := abs_sub_abs_le_abs_sub z.im s.im
        rw [hR] at h2; linarith
      linarith
    calc ‖f z‖ ≤ B * (1 + ‖z‖) ^ 2 := hgrow z hzre
      _ ≤ B * (5 * T) ^ 2 := by gcongr
      _ = 25 * B * T ^ 2 := by ring
      _ ≤ _ := hkey
  have han : AnalyticOnNhd ℂ f (closedBall z0 R) := fun z _ => hf.analyticAt z
  have hfz0ne : f z0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hfz0; have : 0 < b * r ^ 2 := by positivity
    linarith
  obtain ⟨Lz, hL1, -, hL3⟩ := landau_with_zeros f z0 R M hR0 hM0 han hfz0ne hbound
  have hLnil : Lz = [] := List.eq_nil_iff_forall_not_mem.mpr fun u hu => hzf u (hL1 u hu).1 (hL1 u hu).2
  have hs8 : s ∈ closedBall z0 (R / 8) := by
    rw [mem_closedBall, dist_eq_norm]
    have hn := Complex.norm_le_abs_re_add_abs_im (s - z0)
    have hre : (s - z0).re = s.re - (1 + r) := by rw [sub_re, hz0re]
    have him : (s - z0).im = 0 := by rw [sub_im, hz0im, sub_self]
    rw [hre, him, abs_zero, add_zero] at hn
    have hR8 : R / 8 = 2 * r := by rw [hR]; ring
    rw [hR8]; refine hn.trans ?_; rw [abs_le]; constructor <;> linarith
  have hsne : f s ≠ 0 := hzf s (closedBall_subset_closedBall (by linarith) hs8)
  refine ⟨hsne, ?_⟩
  have h := hL3 s hs8 hsne
  rw [hLnil, lzS_nil, sub_zero] at h
  refine h.trans ?_
  have e : 96 * M / R = 6 * ℓ * (Mc + 4 * ℓ) / c₂ := by rw [hR, hr, hM]; field_simp; ring
  rw [e, div_le_iff₀ hc₂0]
  have e2 : 6 * (Mc + 4) / c₂ * ℓ ^ 2 * c₂ = 6 * (Mc + 4) * ℓ ^ 2 := by field_simp
  rw [e2]
  have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Mc) hℓ0.le) (by linarith : (0 : ℝ) ≤ ℓ - 1)
  nlinarith

/-- `A = −f'/f` on the whole rectangle `1 − c₂/log T ≤ σ ≤ 2`, `|t| ≤ T`, from `pe_disc` and the bound on `σ > 1`. -/
theorem pe_A_bounds (f : ℂ → ℂ) (hf : Differentiable ℂ f) {B b c δ K₁ : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hc : 0 < c) (hδ : 0 < δ)
    (hgrow : ∀ z : ℂ, 1 / 2 < z.re → ‖f z‖ ≤ B * (1 + ‖z‖) ^ 2)
    (hlow : ∀ r t : ℝ, 0 < r → r ≤ 1 → b * r ^ 2 ≤ ‖f (((1 + r : ℝ) : ℂ) + (t : ℂ) * I)‖)
    (hzero : ∀ ρ : ℂ, f ρ = 0 → (|ρ.im| < 2 → ρ.re ≤ 1 - δ) ∧
      (2 ≤ |ρ.im| → ρ.re ≤ 1 - c / Real.log |ρ.im|))
    (hK₁ : 0 ≤ K₁)
    (hser : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → f s ≠ 0 ∧ ‖deriv f s / f s‖ ≤ K₁ / (s.re - 1) + K₁) :
    (∀ s : ℂ, 1 < s.re → s.re ≤ 2 → DifferentiableAt ℂ (fun z => -deriv f z / f z) s ∧
      ‖-deriv f s / f s‖ ≤ K₁ / (s.re - 1) + K₁) ∧
    ∃ c₂ K₂ : ℝ, 0 < c₂ ∧ 0 ≤ K₂ ∧ ∀ T : ℝ, 3 ≤ T → ∀ s : ℂ, 1 - c₂ / Real.log T ≤ s.re → s.re ≤ 2 →
      |s.im| ≤ T → DifferentiableAt ℂ (fun z => -deriv f z / f z) s ∧ ‖-deriv f s / f s‖ ≤ K₂ * Real.log T ^ 2 := by
  have hdA : ∀ s : ℂ, f s ≠ 0 → DifferentiableAt ℂ (fun z => -deriv f z / f z) s := fun s h =>
    ((hf.analyticAt s).deriv.differentiableAt.neg).div (hf s) h
  have hneg : ∀ s : ℂ, ‖-deriv f s / f s‖ = ‖deriv f s / f s‖ := fun s => by rw [neg_div, norm_neg]
  refine ⟨fun s h1 h2 => ⟨hdA s (hser s h1 h2).1, by rw [hneg]; exact (hser s h1 h2).2⟩, ?_⟩
  obtain ⟨c₂, K₂, hc₂, hK₂, hD⟩ := pe_disc f hf hB hb hc hδ hgrow hlow hzero
  refine ⟨c₂, K₂ + K₁ / c₂ + K₁, hc₂, by positivity, fun T hT s hs1 hs2 hsT => ?_⟩
  have hℓ1 : 1 ≤ Real.log T := pe_one_le_log hT
  have hℓ2 : Real.log T ≤ Real.log T ^ 2 := by nlinarith
  have hℓsq : 1 ≤ Real.log T ^ 2 := by nlinarith
  by_cases hcase : s.re ≤ 1 + c₂ / Real.log T
  · obtain ⟨hne, hb'⟩ := hD T hT s hs1 hcase hsT
    refine ⟨hdA s hne, ?_⟩
    rw [hneg]
    refine hb'.trans ?_
    have : 0 ≤ (K₁ / c₂ + K₁) * Real.log T ^ 2 := by positivity
    nlinarith
  · push Not at hcase
    have hr0 : 0 < c₂ / Real.log T := by positivity
    have h1 : 1 < s.re := by linarith
    obtain ⟨hne, hb'⟩ := hser s h1 hs2
    refine ⟨hdA s hne, ?_⟩
    rw [hneg]
    refine hb'.trans ?_
    have h3 : K₁ / (s.re - 1) ≤ K₁ / (c₂ / Real.log T) :=
      div_le_div_of_nonneg_left hK₁ hr0 (by linarith)
    have h4 : K₁ / (c₂ / Real.log T) = K₁ / c₂ * Real.log T := by field_simp
    have h5 : K₁ / c₂ * Real.log T ≤ K₁ / c₂ * Real.log T ^ 2 := by
      have : 0 ≤ K₁ / c₂ := by positivity
      nlinarith
    have h6 : K₁ ≤ K₁ * Real.log T ^ 2 := by nlinarith
    have h7 : 0 ≤ K₂ * Real.log T ^ 2 := by positivity
    nlinarith

/-! ### `ζ`: the inputs for `f = (s − 1) ζ(s)` -/

/-- On `Re s = 2` the identity needs no hypothesis: `ζ ≠ 0` there. -/
theorem pe_logDeriv_eq_A_line (t : ℝ) :
    LSeries vkLam (vkLine 2 t) = vkA (vkLine 2 t) + 1 / (vkLine 2 t - 1) := by
  have hre : 1 < (vkLine 2 t).re := by rw [vkLine_re]; norm_num
  have hne : vkLine 2 t ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [vkLine_re] at this; norm_num at this
  rw [vkA_eq hne (riemannZeta_ne_zero_of_one_lt_re hre),
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
  ring

theorem pe_diff_eq {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : 0 < x) (hKA : Integrable (fun t : ℝ => vkK δ x (vkLine 2 t) * vkA (vkLine 2 t))) :
    ∑' n : ℕ, vkLam n * ((vkW δ (n / x) : ℝ) : ℂ) - ∫ u : ℝ in Ioi 1, ((vkW δ (u / x) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, vkK δ x (vkLine 2 t) * vkA (vkLine 2 t) := by
  have hK1 : Integrable (fun t : ℝ => vkK δ x (vkLine 2 t) * (1 / (vkLine 2 t - 1))) := by
    have hcont : Continuous (fun t : ℝ => vkK δ x (vkLine 2 t) * (1 / (vkLine 2 t - 1))) :=
      (vkK_line_continuous hδ hx (by norm_num)).mul vk_inv_line_continuous
    refine ((vk_dom_integrable (r := 2) (by norm_num) (576 * δ ^ (-(1 : ℝ)))).const_mul
      (x ^ (2 : ℝ))).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    unfold vkK
    rw [norm_mul, norm_mul, vk_cpow_line_norm hx]
    have h1 : ‖1 / (vkLine 2 t - 1)‖ ≤ 1 := by
      have : 1 ≤ ‖vkLine 2 t - 1‖ := by
        have := Complex.abs_re_le_norm (vkLine 2 t - 1)
        rw [sub_re, vkLine_re] at this; norm_num at this; linarith
      rw [norm_div, norm_one]; exact div_le_one_of_le₀ this (norm_nonneg _)
    have h2 := vkPhi_line_bound hδ hδ1 (by norm_num) le_rfl t
    have h3 : 0 ≤ x ^ (2 : ℝ) := by positivity
    calc x ^ (2 : ℝ) * ‖vkPhi δ (vkLine 2 t)‖ * ‖1 / (vkLine 2 t - 1)‖
        ≤ x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ))) * 1 := by gcongr
      _ = _ := by ring
  rw [vk_sum_eq hδ hδ1 hx, vk_int_eq hδ hδ1 hx, ← smul_sub, ← integral_sub ?_ hK1]
  · refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) (integral_congr_ae (Eventually.of_forall fun t => ?_))
    simp only
    rw [pe_logDeriv_eq_A_line t]; ring
  · refine (hKA.add hK1).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    rw [pe_logDeriv_eq_A_line t]; ring

/-- `‖Z(s)‖ ≤ 1 + 3K ‖s‖²` on `Re s > 1/2`, `Z(s) = (s − 1) ζ(s)`. -/
theorem pe_Z_norm_le {z : ℂ} (hz : 1 / 2 < z.re) :
    ‖vkZ z‖ ≤ 1 + 3 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) * ‖z‖ ^ 2 := by
  set K : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) with hKdef
  have hK : 0 ≤ K := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  have hz0 : 1 / 2 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
  by_cases h1 : z = 1
  · subst h1; rw [vkZ_one, norm_one]; nlinarith [norm_nonneg (1 : ℂ)]
  · have hne : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
    rw [vkZ_eq h1, norm_mul]
    have hζ := riemannZeta_norm_le hz h1
    have hz1 : ‖z - 1‖ ≤ 3 * ‖z‖ := by
      have := norm_sub_le z 1; rw [norm_one] at this; linarith
    calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ ‖z - 1‖ * (1 / ‖z - 1‖ + ‖z‖ * K) :=
          mul_le_mul_of_nonneg_left hζ hne.le
      _ = 1 + ‖z - 1‖ * ‖z‖ * K := by field_simp
      _ ≤ 1 + 3 * ‖z‖ * ‖z‖ * K := by gcongr
      _ = 1 + 3 * K * ‖z‖ ^ 2 := by ring


theorem pe_zeta_grow : ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 1 / 2 < z.re → ‖vkZ z‖ ≤ B * (1 + ‖z‖) ^ 2 := by
  set K : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) with hK
  have hK0 : 0 ≤ K := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  refine ⟨1 + 3 * K, by positivity, fun z hz => ?_⟩
  have h := pe_Z_norm_le hz
  rw [← hK] at h
  have h1 : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by gcongr; linarith
  have h2 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  nlinarith

theorem pe_zeta_low : ∃ b : ℝ, 0 < b ∧ ∀ r t : ℝ, 0 < r → r ≤ 1 →
    b * r ^ 2 ≤ ‖vkZ (((1 + r : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨C, hC, hCb⟩ := pe_zeta_real_le
  refine ⟨1 / C, by positivity, fun r t hr hr1 => ?_⟩
  set s : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * I with hsdef
  have hsre : s.re = 1 + r := by simp [hsdef]
  have hs1 : 1 < s.re := by linarith
  have hne : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; linarith
  have hmul := LSeries_one_mul_Lseries_moebius hs1
  rw [LSeries_one_eq_riemannZeta hs1] at hmul
  have hlow := pe_lower_of_mul (g := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (fun n => by
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    rw [Complex.norm_intCast]; exact_mod_cast this) hs1 hmul
  have hz := hCb (1 + r) (by linarith) (by linarith)
  rw [hsre] at hlow
  have hz' : ‖riemannZeta ((1 + r : ℝ) : ℂ)‖ ≤ C / r := by
    have : (1 + r) - 1 = r := by ring
    rw [this] at hz; exact hz
  have hζ : r / C ≤ ‖riemannZeta s‖ := by
    rw [div_le_iff₀ hC]
    have h3 : ‖riemannZeta ((1 + r : ℝ) : ℂ)‖ * ‖riemannZeta s‖ ≤ C / r * ‖riemannZeta s‖ :=
      mul_le_mul_of_nonneg_right hz' (norm_nonneg _)
    have h4 : C / r * ‖riemannZeta s‖ * r = C * ‖riemannZeta s‖ := by field_simp
    nlinarith [norm_nonneg (riemannZeta s)]
  have hsm : r ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [sub_re, hsre, one_re] at this; rw [show 1 + r - 1 = r by ring, abs_of_pos hr] at this; exact this
  rw [vkZ_eq hne, norm_mul]
  calc 1 / C * r ^ 2 = r * (r / C) := by ring
    _ ≤ ‖s - 1‖ * ‖riemannZeta s‖ := mul_le_mul hsm hζ (by positivity) (norm_nonneg _)

theorem pe_vkZ_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : vkZ s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, vkZ_one]; exact one_ne_zero
  · rw [vkZ_eq h1]; exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

theorem pe_zeta_zero (c : ℝ) (hZ : ZeroFreeRegion c) : ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℂ, vkZ ρ = 0 →
    (|ρ.im| < 2 → ρ.re ≤ 1 - δ) ∧ (2 ≤ |ρ.im| → ρ.re ≤ 1 - c / Real.log |ρ.im|) := by
  obtain ⟨δ, hδ, hlow⟩ := pe_lowZeros vkZ vkZ_differentiable.continuous fun s hs => pe_vkZ_ne_zero hs
  refine ⟨δ, hδ, fun ρ hρ => ⟨hlow ρ hρ, fun h2 => ?_⟩⟩
  have hne : ρ ≠ 1 := by intro h; rw [h, vkZ_one] at hρ; exact one_ne_zero hρ
  rw [vkZ_eq hne] at hρ
  have hζ : riemannZeta ρ = 0 := (mul_eq_zero.mp hρ).resolve_left (sub_ne_zero.mpr hne)
  exact hZ ρ hζ h2

theorem pe_zeta_ser : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
    vkZ s ≠ 0 ∧ ‖deriv vkZ s / vkZ s‖ ≤ K₁ / (s.re - 1) + K₁ := by
  obtain ⟨A0, hA0⟩ := poleBound_exists
  refine ⟨2 + |A0|, by positivity, fun s h1 h2 => ⟨pe_vkZ_ne_zero h1.le, ?_⟩⟩
  have hne : s ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1
  have hA : deriv vkZ s / vkZ s = -LSeries vkLam s + 1 / (s - 1) := by
    have e1 : deriv vkZ s / vkZ s = -vkA s := by unfold vkA; ring
    rw [e1, vkA_eq hne hζ, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1]
    ring
  have hpos : 0 < s.re - 1 := by linarith
  have hL := pe_norm_LSeries_le vkLam (fun n => by
    simp only [vkLam, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact le_rfl) h1
  have hP := hA0 s.re h1 h2
  have hinv : ‖1 / (s - 1)‖ ≤ 1 / (s.re - 1) := by
    rw [norm_div, norm_one]
    apply one_div_le_one_div_of_le hpos
    have := Complex.abs_re_le_norm (s - 1)
    rw [sub_re, one_re, abs_of_pos hpos] at this; exact this
  rw [hA]
  have hK : 2 / (s.re - 1) + |A0| ≤ (2 + |A0|) / (s.re - 1) + (2 + |A0|) := by
    have : 0 ≤ |A0| / (s.re - 1) := by positivity
    rw [add_div]; linarith [le_abs_self A0]
  calc ‖-LSeries vkLam s + 1 / (s - 1)‖ ≤ ‖LSeries vkLam s‖ + ‖1 / (s - 1)‖ := by
        rw [← norm_neg (LSeries vkLam s)]; exact norm_add_le _ _
    _ ≤ (1 / (s.re - 1) + A0) + 1 / (s.re - 1) := by linarith
    _ ≤ 2 / (s.re - 1) + |A0| := by
        have := le_abs_self A0
        have e : 1 / (s.re - 1) + 1 / (s.re - 1) = 2 / (s.re - 1) := by ring
        linarith
    _ ≤ _ := hK

/-- The smoothed error for `ψ`: `|S(x, δ) − I(x, δ)| ≤ C x δ⁻¹ e^{−2c'√log x}` from a de la Vallée Poussin region. -/
theorem pe_zeta_smoothed (c : ℝ) (hc : 0 < c) (hZ : ZeroFreeRegion c) :
    ∃ c' C x0 : ℝ, 0 < c' ∧ 0 ≤ C ∧ 1 ≤ x0 ∧ ∀ x δ : ℝ, x0 ≤ x → 0 < δ → δ ≤ 1 →
      |(∑' n : ℕ, ArithmeticFunction.vonMangoldt n * vkW δ (n / x)) - ∫ u : ℝ in Ioi 1, vkW δ (u / x)|
        ≤ C * x * δ ^ (-(1 : ℝ)) * Real.exp (-(2 * c' * Real.sqrt (Real.log x))) := by
  obtain ⟨B, hB, hgrow⟩ := pe_zeta_grow
  obtain ⟨b, hb, hlow⟩ := pe_zeta_low
  obtain ⟨δ0, hδ0, hzero⟩ := pe_zeta_zero c hZ
  obtain ⟨K₁, hK₁, hser⟩ := pe_zeta_ser
  obtain ⟨hA1, c₂, K₂, hc₂, hK₂, hA2⟩ :=
    pe_A_bounds vkZ vkZ_differentiable hB hb hc hδ0 hgrow hlow hzero hK₁ hser
  obtain ⟨c', C, x0, hc', hC, hx0, hmain⟩ := pe_contour (fun z => -deriv vkZ z / vkZ z) hK₁ hA1 hc₂ hK₂
    (T0 := 3) hA2
  refine ⟨c', 1 / (2 * Real.pi) * C, x0, hc', by positivity, hx0, fun x δ hx hδ hδ1 => ?_⟩
  have hx1 : 1 ≤ x := le_trans hx0 hx
  have hx0' : 0 < x := by linarith
  have hAeq : (fun z => -deriv vkZ z / vkZ z) = vkA := by funext z; unfold vkA; ring
  have hA1' : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → DifferentiableAt ℂ vkA s ∧ ‖vkA s‖ ≤ K₁ / (s.re - 1) + K₁ :=
    fun s h1 h2 => by rw [← hAeq]; exact hA1 s h1 h2
  have hmain' : ‖∫ t : ℝ, vkK δ x (vkLine 2 t) * vkA (vkLine 2 t)‖ ≤
      C * x * δ ^ (-(1 : ℝ)) * Real.exp (-(2 * c' * Real.sqrt (Real.log x))) := hmain x δ hx hδ hδ1
  have hcont2 : Continuous (fun t : ℝ => vkK δ x (vkLine 2 t) * vkA (vkLine 2 t)) := by
    rw [continuous_iff_continuousAt]; intro t
    have hre : 1 < (vkLine 2 t).re := by rw [vkLine_re]; norm_num
    have hd := (hA1' (vkLine 2 t) hre (by rw [vkLine_re])).1
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) (vkLine 2 t) :=
      differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hx0'.ne'))
    have h2 := vkPhi_differentiableAt hδ (s := vkLine 2 t) (by linarith)
    exact (((h1.mul h2).mul hd).continuousAt).comp (vkLine_continuous 2).continuousAt
  have hKAint : Integrable (fun t : ℝ => vkK δ x (vkLine 2 t) * vkA (vkLine 2 t)) := by
    refine (vk_dom_integrable (r := 2) (by norm_num) (x ^ (2 : ℝ) * 576 * δ ^ (-(1 : ℝ)) * (K₁ + K₁))).mono'
      hcont2.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hre : 1 < (vkLine 2 t).re := by rw [vkLine_re]; norm_num
    have hA := (hA1' (vkLine 2 t) hre (by rw [vkLine_re])).2
    rw [vkLine_re] at hA; norm_num at hA
    have hK := pe_K_bound hδ hδ1 hx0' (s := vkLine 2 t) (by rw [vkLine_re]; norm_num) (by rw [vkLine_re])
    rw [vkLine_re, vkLine_im] at hK
    rw [norm_mul]
    calc ‖vkK δ x (vkLine 2 t)‖ * ‖vkA (vkLine 2 t)‖
        ≤ (x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)))) * (K₁ + K₁) :=
          mul_le_mul hK (by linarith) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hid := pe_diff_eq hδ hδ1 hx0' hKAint
  have hS : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * vkW δ (n / x) : ℝ) : ℂ) =
      ∑' n : ℕ, vkLam n * ((vkW δ (n / x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; push_cast; rfl
  have hI : ((∫ u : ℝ in Ioi 1, vkW δ (u / x) : ℝ) : ℂ) = ∫ u : ℝ in Ioi 1, ((vkW δ (u / x) : ℝ) : ℂ) :=
    integral_ofReal.symm
  have hcn : ‖((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * vkW δ (n / x) -
      ∫ u : ℝ in Ioi 1, vkW δ (u / x) : ℝ) : ℂ)‖ =
      |(∑' n : ℕ, ArithmeticFunction.vonMangoldt n * vkW δ (n / x)) - ∫ u : ℝ in Ioi 1, vkW δ (u / x)| :=
    Complex.norm_real _
  rw [← hcn, Complex.ofReal_sub, hS, hI, hid, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, vkK δ x (vkLine 2 t) * vkA (vkLine 2 t)‖
      ≤ 1 / (2 * Real.pi) * (C * x * δ ^ (-(1 : ℝ)) * Real.exp (-(2 * c' * Real.sqrt (Real.log x)))) := by
        gcongr
    _ = _ := by ring

theorem pe_psi_le (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤ n * Real.log n := by
  calc ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log n := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        have h1 : (0 : ℝ) < k := by exact_mod_cast hk'.1
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log h1 (by exact_mod_cast hk'.2))
    _ = n * Real.log n := by simp

theorem pe_psi_nonneg (n : ℕ) : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem pe_sqrt_le_self {L : ℝ} (hL : 1 ≤ L) : Real.sqrt L ≤ L := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

theorem pe_one_le_sqrt {L : ℝ} (hL : 1 ≤ L) : 1 ≤ Real.sqrt L := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hL

theorem pe_sqrt_log_shift {N x' : ℝ} (hN : 3 ≤ N) (hx' : N / 2 ≤ x') :
    Real.sqrt (Real.log N) - 1 ≤ Real.sqrt (Real.log x') := by
  have hL : 1 ≤ Real.log N := pe_one_le_log hN
  have hu := pe_one_le_sqrt hL
  have hlx : Real.log N - Real.log 2 ≤ Real.log x' := by
    rw [← Real.log_div (by linarith) (by norm_num)]
    exact Real.log_le_log (by linarith) hx'
  have hsq : (Real.sqrt (Real.log N) - 1) ^ 2 ≤ Real.log x' := by
    have h2 := Real.log_two_lt_d9
    have hs : Real.sqrt (Real.log N) ^ 2 = Real.log N := Real.sq_sqrt (by linarith)
    nlinarith
  calc Real.sqrt (Real.log N) - 1 = Real.sqrt ((Real.sqrt (Real.log N) - 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ Real.sqrt (Real.log x') := Real.sqrt_le_sqrt hsq

set_option maxHeartbeats 1600000 in
/-- **The prime number theorem with the de la Vallée Poussin error term, from a zero-free region**:
`Re ρ ≤ 1 − c/log|Im ρ|` ⟹ `ψ(n) = n + O(n e^{−c'√log n})`. -/
theorem pnt_of_zeroFreeRegion (c : ℝ) (hc : 0 < c) (hZ : ZeroFreeRegion c) :
    ∃ c' C : ℝ, 0 < c' ∧ ∀ n : ℕ, 2 ≤ n →
      |psiPNT n - (n : ℝ)| ≤ C * n * Real.exp (-c' * Real.sqrt (Real.log n)) := by
  obtain ⟨c₀, C₀, x0, hc₀, hC₀, hx0, hB⟩ := pe_zeta_smoothed c hc hZ
  set e : ℝ := min c₀ 1 with he
  have he0 : 0 < e := lt_min hc₀ one_pos
  have hec : e ≤ c₀ := min_le_left _ _
  set X : ℝ := 3 * x0 with hX
  have hX3 : 3 ≤ X := by linarith
  set m0 : ℝ := Real.exp (-(e * Real.sqrt (Real.log X))) with hm0def
  have hm0 : 0 < m0 := Real.exp_pos _
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  set Csmall : ℝ := (Real.log X + 1) / m0 with hCs
  have hCs0 : 0 ≤ Csmall := by positivity
  set Cbig : ℝ := 2 + C₀ * Real.exp (2 * e) with hCb
  have hCb0 : 0 ≤ Cbig := by positivity
  refine ⟨e, Cbig + Csmall, he0, fun n hn => ?_⟩
  have hpsi : psiPNT n = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := rfl
  set ψ : ℝ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k with hψ
  set N : ℝ := (n : ℝ) with hNdef
  have hN2 : 2 ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hn1 : 1 ≤ n := by omega
  set u : ℝ := Real.sqrt (Real.log N) with hudef
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  set E : ℝ := Real.exp (-(e * u)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hgoal : Real.exp (-e * Real.sqrt (Real.log N)) = E := by rw [hEdef, hudef]; ring_nf
  rw [hpsi, hgoal]
  have hψ0 : 0 ≤ ψ := pe_psi_nonneg n
  have hψle : ψ ≤ N * Real.log N := pe_psi_le n
  have hNE : 0 ≤ N * E := by positivity
  by_cases hbig : X ≤ N
  · have hN3 : 3 ≤ N := by linarith
    have hL1 : 1 ≤ Real.log N := pe_one_le_log hN3
    have hu1 : 1 ≤ u := pe_one_le_sqrt hL1
    have hδ1 : E ≤ 1 := by rw [hEdef]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hδinv : E ^ (-(1 : ℝ)) = Real.exp (e * u) := by
      rw [Real.rpow_neg_one, hEdef, Real.exp_neg, inv_inv]
    have hx0N : x0 ≤ N := by linarith
    -- at `x = N`
    have hup := hB N E hx0N hE0 hδ1
    have hb1 : C₀ * N * E ^ (-(1 : ℝ)) * Real.exp (-(2 * c₀ * u)) ≤ C₀ * (N * E) := by
      rw [hδinv, mul_assoc C₀ N, mul_assoc C₀ (N * _), mul_assoc N]
      gcongr
      rw [← Real.exp_add, hEdef]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hS1 : ψ ≤ ∑' k : ℕ, ArithmeticFunction.vonMangoldt k * vkW E (k / N) := vk_psi_le_S hE0 hn1
    have hI1 := vk_I_le hE0 (by linarith : (1 : ℝ) ≤ N)
    -- at `x' = N/(1+δ)`
    set x' : ℝ := N / (1 + E) with hx'
    have hx'2 : N / 2 ≤ x' := by
      rw [hx']; exact div_le_div_of_nonneg_left hN0.le (by linarith) (by linarith)
    have hx'N : x' ≤ N := div_le_self hN0.le (by linarith)
    have hx'0 : x0 ≤ x' := by linarith
    have hx'1 : 1 ≤ x' := by linarith
    have hx'low : N - E * N ≤ x' := by
      rw [hx', le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg hN0.le (sq_nonneg E)]
    have hlo := hB x' E hx'0 hE0 hδ1
    have hshift := pe_sqrt_log_shift hN3 hx'2
    have hb2 : C₀ * x' * E ^ (-(1 : ℝ)) * Real.exp (-(2 * c₀ * Real.sqrt (Real.log x'))) ≤
        C₀ * Real.exp (2 * e) * (N * E) := by
      rw [hδinv]
      have h1 : Real.exp (e * u) * Real.exp (-(2 * c₀ * Real.sqrt (Real.log x'))) ≤ Real.exp (2 * e) * E := by
        rw [← Real.exp_add, hEdef, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hs0 : 0 ≤ Real.sqrt (Real.log x') := Real.sqrt_nonneg _
        have : e * (u - 1) ≤ c₀ * Real.sqrt (Real.log x') := by
          calc e * (u - 1) ≤ e * Real.sqrt (Real.log x') := by gcongr
            _ ≤ c₀ * Real.sqrt (Real.log x') := by gcongr
        nlinarith
      calc C₀ * x' * Real.exp (e * u) * Real.exp (-(2 * c₀ * Real.sqrt (Real.log x')))
          = C₀ * x' * (Real.exp (e * u) * Real.exp (-(2 * c₀ * Real.sqrt (Real.log x')))) := by ring
        _ ≤ C₀ * N * (Real.exp (2 * e) * E) := by gcongr
        _ = _ := by ring
    have hS2 : ∑' k : ℕ, ArithmeticFunction.vonMangoldt k * vkW E (k / x') ≤ ψ := vk_S_le_psi hE0 hn1
    have hI2 := vk_I_ge hE0 hx'1
    have hone : 1 ≤ N * E := by
      have h1 : Real.exp (-Real.log N) ≤ E := by
        rw [hEdef]; apply Real.exp_le_exp.mpr
        have := pe_sqrt_le_self hL1
        have hle1 : e ≤ 1 := min_le_right _ _
        nlinarith
      rw [Real.exp_neg, Real.exp_log hN0] at h1
      have := mul_le_mul_of_nonneg_left h1 hN0.le
      rwa [mul_inv_cancel₀ hN0.ne'] at this
    have hexp2 : 0 ≤ C₀ * Real.exp (2 * e) * (N * E) := by positivity
    have hC₀le : C₀ * (N * E) ≤ C₀ * Real.exp (2 * e) * (N * E) := by
      have : (1 : ℝ) ≤ Real.exp (2 * e) := Real.one_le_exp (by linarith)
      have h0 : 0 ≤ C₀ * (N * E) := by positivity
      nlinarith
    have hCbig : Cbig * (N * E) = 2 * (N * E) + C₀ * Real.exp (2 * e) * (N * E) := by rw [hCb]; ring
    have hEN : E * N = N * E := by ring
    have hupper : ψ - N ≤ Cbig * (N * E) := by
      have := (abs_le.mp hup).2
      rw [hCbig]; linarith
    have hlower : N - ψ ≤ Cbig * (N * E) := by
      have := (abs_le.mp hlo).1
      rw [hCbig]; linarith
    have hCs : 0 ≤ Csmall * (N * E) := by positivity
    have hsplit : (Cbig + Csmall) * N * E = Cbig * (N * E) + Csmall * (N * E) := by ring
    rw [hsplit, abs_le]; constructor <;> linarith
  · push Not at hbig
    have hlogN : Real.log N ≤ Real.log X := Real.log_le_log hN0 hbig.le
    have hEm : m0 ≤ E := by
      rw [hm0def, hEdef]; apply Real.exp_le_exp.mpr
      have : u ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt hlogN
      nlinarith
    have h1 : |ψ - N| ≤ N * (Real.log X + 1) := by
      rw [abs_le]; constructor <;> nlinarith
    have h2 : N * (Real.log X + 1) ≤ Csmall * (N * E) := by
      rw [hCs, div_mul_eq_mul_div, le_div_iff₀ hm0]
      have := mul_le_mul_of_nonneg_left hEm (by positivity : (0 : ℝ) ≤ N * (Real.log X + 1))
      nlinarith
    have hCbNE : 0 ≤ Cbig * (N * E) := by positivity
    have hsplit : (Cbig + Csmall) * N * E = Cbig * (N * E) + Csmall * (N * E) := by ring
    rw [hsplit]; linarith

/-- **The prime number theorem with error term**, unconditional: `ψ(n) = n + O(n e^{−c'√log n})`. -/
theorem pnt_error :
    ∃ c' C : ℝ, 0 < c' ∧ ∀ n : ℕ, 2 ≤ n →
      |psiPNT n - (n : ℝ)| ≤ C * n * Real.exp (-c' * Real.sqrt (Real.log n)) := by
  obtain ⟨c, hc, hZ⟩ := zeroFreeRegion_exists
  exact pnt_of_zeroFreeRegion c hc hZ

/-! ### The smoothed sum and the weight for a general coefficient (V32, `LadderConverse.lean`) -/

/-- The `n`-th term of the sum side on `Re s = 2`, for a coefficient `a`. -/
noncomputable def pecF2 (a : ℕ → ℂ) (δ x : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term a (vkLine 2 t) n * vkK δ x (vkLine 2 t)

theorem pec_norm_term_line (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term a (vkLine 2 t) n‖ = ‖LSeries.term a (2 : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, vkLine_two_re]; simp

theorem pecF2_bound (a : ℕ → ℂ) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (n : ℕ) (t : ℝ) :
    ‖pecF2 a δ x n t‖ ≤ ‖LSeries.term a (2 : ℂ) n‖ * (x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) *
      (1 + |t|) ^ (-(2 : ℝ)))) := by
  unfold pecF2 vkK
  rw [norm_mul, norm_mul, pec_norm_term_line, vk_cpow_line_norm hx]
  gcongr
  exact vkPhi_line_bound hδ hδ1 (by norm_num) le_rfl t

theorem pecF2_continuous (a : ℕ → ℂ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (n : ℕ) :
    Continuous (pecF2 a δ x n) := by
  unfold pecF2
  refine Continuous.mul ?_ (vkK_line_continuous hδ hx (by norm_num))
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]; exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div (Continuous.const_cpow (vkLine_continuous 2)
      (Or.inl (by exact_mod_cast hn))) (fun t => by
        apply Complex.cpow_ne_zero_iff_of_exponent_ne_zero _ |>.mpr
        · exact_mod_cast hn
        · intro h; have := congrArg Complex.re h; rw [vkLine_re] at this; simp at this)

theorem pecF2_integrable (a : ℕ → ℂ) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (n : ℕ) :
    Integrable (pecF2 a δ x n) :=
  ((vk_dom_integrable (r := 2) (by norm_num) (576 * δ ^ (-(1 : ℝ)))).const_mul
      (‖LSeries.term a (2 : ℂ) n‖ * x ^ (2 : ℝ))).mono'
    (pecF2_continuous a hδ hx n).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      have := pecF2_bound a hδ hδ1 hx n t
      calc _ ≤ _ := this
        _ = _ := by ring)

theorem pec_term_eq (a : ℕ → ℂ) (ha0 : a 0 = 0) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (n : ℕ) :
    a n * ((vkW δ (n / x) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, pecF2 a δ x n t := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [pecF2, LSeries.term_zero, ha0]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpt : ∀ t : ℝ, a n * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-vkLine 2 t) * vkPhi δ (vkLine 2 t))
        = pecF2 a δ x n t := by
      intro t
      rw [vk_cpow_div hn0 hx, Complex.cpow_neg]
      unfold pecF2 vkK
      rw [LSeries.term_of_ne_zero hn]
      push_cast
      ring
    rw [vkW_inversion hδ hδ1 (div_pos hn0 hx), mul_smul_comm, ← integral_const_mul]
    exact congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) (integral_congr_ae (Eventually.of_forall hpt))

theorem pec_sum_eq (a : ℕ → ℂ) (ha0 : a 0 = 0) (hsum : Summable (fun n => ‖LSeries.term a (2 : ℂ) n‖))
    {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) :
    ∑' n : ℕ, a n * ((vkW δ (n / x) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℝ) •
      ∫ t : ℝ, LSeries a (vkLine 2 t) * vkK δ x (vkLine 2 t) := by
  set D : ℝ := ∫ t : ℝ, x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ))) with hD
  have hgi : Integrable (fun t : ℝ => x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)))) :=
    (vk_dom_integrable (r := 2) (by norm_num) (576 * δ ^ (-(1 : ℝ)))).const_mul (x ^ (2 : ℝ))
  have hs : Summable (fun n => ∫ t : ℝ, ‖pecF2 a δ x n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
      (hsum.mul_right D)
    calc ∫ t : ℝ, ‖pecF2 a δ x n t‖ ≤ ∫ t : ℝ, ‖LSeries.term a (2 : ℂ) n‖ *
          (x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)))) :=
          integral_mono (pecF2_integrable a hδ hδ1 hx n).norm (hgi.const_mul _) (fun t => pecF2_bound a hδ hδ1 hx n t)
      _ = ‖LSeries.term a (2 : ℂ) n‖ * D := by rw [integral_const_mul]
  have hH := hasSum_integral_of_summable_integral_norm (fun n => pecF2_integrable a hδ hδ1 hx n) hs
  have hterm : (fun n : ℕ => a n * ((vkW δ (n / x) : ℝ) : ℂ)) =
      fun n => (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, pecF2 a δ x n t := funext (pec_term_eq a ha0 hδ hδ1 hx)
  rw [hterm, (hH.const_smul ((1 / (2 * Real.pi) : ℝ))).tsum_eq]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  show ∑' n : ℕ, pecF2 a δ x n t = LSeries a (vkLine 2 t) * vkK δ x (vkLine 2 t)
  unfold pecF2
  rw [tsum_mul_right]
  rfl

theorem pec_Icc_eq_Ioc (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- `‖Σ a(k) φ_δ(k/m) − Σ_{k ≤ m} a(k)‖ ≤ δ m log(2m)` when `‖a k‖ ≤ Λ(k)` and `a 0 = 0`. -/
theorem pec_unsmooth (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (hle : ∀ k : ℕ, ‖a k‖ ≤ ArithmeticFunction.vonMangoldt k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖(∑' k : ℕ, a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ)) - ∑ k ∈ Finset.Icc 1 m, a k‖ ≤
      δ * m * Real.log (2 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set M : ℕ := ⌊(1 + δ) * (m : ℝ)⌋₊ with hMdef
  have hMle : (M : ℝ) ≤ (1 + δ) * m := Nat.floor_le (by positivity)
  have hmM : m ≤ M := Nat.le_floor (by nlinarith)
  have hzero : ∀ k ∉ Finset.Icc 1 M, a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ) = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp [ha0]
    · have hkM : M + 1 ≤ k := by
        by_contra h; exact hk (Finset.mem_Icc.mpr ⟨hpos, by omega⟩)
      have h1 : (1 + δ) * (m : ℝ) < k := by
        have := Nat.lt_floor_add_one ((1 + δ) * (m : ℝ))
        have h2 : ((M + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hkM
        push_cast at h2; linarith
      rw [vk_W_div_eq_zero hδ hm0 h1.le]; simp
  rw [tsum_eq_sum hzero, pec_Icc_eq_Ioc, pec_Icc_eq_Ioc,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) hmM]
  have hone : ∑ k ∈ Finset.Ioc 0 m, a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ) = ∑ k ∈ Finset.Ioc 0 m, a k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [vk_W_div_eq_one hδ hm0 (by exact_mod_cast (Finset.mem_Ioc.mp hk).2)]; simp
  rw [hone, add_sub_cancel_left]
  have hlogM : ∀ k ∈ Finset.Ioc m M, ‖a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ)‖ ≤ Real.log (2 * m) := by
    intro k hk
    have hk1 := (Finset.mem_Ioc.mp hk)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le m) hk1.1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (vkW_nonneg hδ _)]
    calc ‖a k‖ * vkW δ (k / (m : ℝ)) ≤ ‖a k‖ * 1 :=
          mul_le_mul_of_nonneg_left (vkW_le_one hδ _) (norm_nonneg _)
      _ ≤ ArithmeticFunction.vonMangoldt k := by rw [mul_one]; exact hle k
      _ ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2 * m) := by
          apply Real.log_le_log hkpos
          have : (k : ℝ) ≤ M := by exact_mod_cast hk1.2
          nlinarith
  calc ‖∑ k ∈ Finset.Ioc m M, a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ)‖
      ≤ ∑ k ∈ Finset.Ioc m M, ‖a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ioc m M, Real.log (2 * m) := Finset.sum_le_sum hlogM
    _ = ((M - m : ℕ) : ℝ) * Real.log (2 * m) := by simp
    _ ≤ δ * m * Real.log (2 * m) := by
        have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hlog0 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
        have : ((M - m : ℕ) : ℝ) ≤ δ * m := by
          rw [Nat.cast_sub hmM]; nlinarith
        exact mul_le_mul_of_nonneg_right this hlog0


/-! ### `L(s, χ)`, `χ ≠ 1` -/

section Chi

variable {N : ℕ} [NeZero N]

theorem pe_chi_grow (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 1 / 2 < z.re → ‖DirichletCharacter.LFunction χ z‖ ≤ B * (1 + ‖z‖) ^ 2 := by
  set K : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) with hK
  have hK0 : 0 ≤ K := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  refine ⟨N * K + 1, by positivity, fun z hz => ?_⟩
  have h := lzc_L_norm_le χ hχ hz
  rw [← hK] at h
  have h1 : ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : 0 ≤ (N : ℝ) * K := by positivity
  have h3 : (N : ℝ) * K * ‖z‖ ≤ (N * K) * (1 + ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left h1 h2
  nlinarith [sq_nonneg (1 + ‖z‖)]

theorem pe_chi_low (χ : DirichletCharacter ℂ N) : ∃ b : ℝ, 0 < b ∧ ∀ r t : ℝ, 0 < r → r ≤ 1 →
    b * r ^ 2 ≤ ‖DirichletCharacter.LFunction χ (((1 + r : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨C, hC, hCb⟩ := pe_zeta_real_le
  refine ⟨1 / C, by positivity, fun r t hr hr1 => ?_⟩
  set s : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * I with hsdef
  have hsre : s.re = 1 + r := by simp [hsdef]
  have hs1 : 1 < s.re := by linarith
  have h1 := DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs1] at h1
  have hlow := pe_lower_of_mul (fun n => by
    simp only [Pi.mul_apply, norm_mul]
    have hm : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := n)
      rw [Complex.norm_intCast]; exact_mod_cast this
    exact mul_le_one₀ (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) hm) hs1 h1
  have hz := hCb (1 + r) (by linarith) (by linarith)
  rw [hsre] at hlow
  have hz' : ‖riemannZeta ((1 + r : ℝ) : ℂ)‖ ≤ C / r := by
    have : (1 + r) - 1 = r := by ring
    rw [this] at hz; exact hz
  set Ls := ‖DirichletCharacter.LFunction χ s‖ with hLs
  have hL0 : 0 ≤ Ls := norm_nonneg _
  have hζ : r / C ≤ Ls := by
    rw [div_le_iff₀ hC]
    have h3 : ‖riemannZeta ((1 + r : ℝ) : ℂ)‖ * Ls ≤ C / r * Ls := mul_le_mul_of_nonneg_right hz' hL0
    have h4 : C / r * Ls * r = C * Ls := by field_simp
    nlinarith
  calc 1 / C * r ^ 2 = r * (r / C) := by ring
    _ ≤ 1 * (r / C) := by gcongr
    _ ≤ Ls := by linarith

theorem pe_chi_logDeriv (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s = -LSeries (chiLamPNT χ) s := by
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs, DirichletCharacter.LFunction_eq_LSeries χ hs]
  have e : LSeries (chiLamPNT χ) s = -deriv (LSeries (fun n => χ n)) s / LSeries (fun n => χ n) s := h
  rw [e]; ring

theorem pe_chiLam_norm (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖chiLamPNT χ n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  unfold chiLamPNT
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)

theorem pe_chi_ser (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
    DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ K₁ / (s.re - 1) + K₁ := by
  obtain ⟨A0, hA0⟩ := poleBound_exists
  refine ⟨1 + |A0|, by positivity, fun s h1 h2 =>
    ⟨DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1.le, ?_⟩⟩
  rw [pe_chi_logDeriv χ h1, norm_neg]
  have hL := pe_norm_LSeries_le (chiLamPNT χ) (pe_chiLam_norm χ) h1
  have hP := hA0 s.re h1 h2
  have hpos : 0 < s.re - 1 := by linarith
  have : 0 ≤ |A0| / (s.re - 1) := by positivity
  have e : (1 + |A0|) / (s.re - 1) = 1 / (s.re - 1) + |A0| / (s.re - 1) := by ring
  rw [e]; linarith [le_abs_self A0]

theorem pe_chi_smoothed (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (c δ0 : ℝ) (hc : 0 < c) (hδ0 : 0 < δ0)
    (hZ : ZeroFreeRegionChi χ c)
    (hL : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → |ρ.im| < 2 → ρ.re ≤ 1 - δ0) :
    ∃ c' C x0 : ℝ, 0 < c' ∧ 0 ≤ C ∧ 1 ≤ x0 ∧ ∀ x δ : ℝ, x0 ≤ x → 0 < δ → δ ≤ 1 →
      ‖∑' n : ℕ, chiLamPNT χ n * ((vkW δ (n / x) : ℝ) : ℂ)‖
        ≤ C * x * δ ^ (-(1 : ℝ)) * Real.exp (-(2 * c' * Real.sqrt (Real.log x))) := by
  set f := DirichletCharacter.LFunction χ with hfdef
  have hfd : Differentiable ℂ f := DirichletCharacter.differentiable_LFunction hχ
  obtain ⟨B, hB, hgrow⟩ := pe_chi_grow χ hχ
  obtain ⟨b, hb, hlow⟩ := pe_chi_low χ
  obtain ⟨K₁, hK₁, hser⟩ := pe_chi_ser χ hχ
  have hzero : ∀ ρ : ℂ, f ρ = 0 → (|ρ.im| < 2 → ρ.re ≤ 1 - δ0) ∧
      (2 ≤ |ρ.im| → ρ.re ≤ 1 - c / Real.log |ρ.im|) := fun ρ hρ => ⟨hL ρ hρ, hZ ρ hρ⟩
  obtain ⟨hA1, c₂, K₂, hc₂, hK₂, hA2⟩ := pe_A_bounds f hfd hB hb hc hδ0 hgrow hlow hzero hK₁ hser
  obtain ⟨c', C, x0, hc', hC, hx0, hmain⟩ := pe_contour (fun z => -deriv f z / f z) hK₁ hA1 hc₂ hK₂
    (T0 := 3) hA2
  refine ⟨c', 1 / (2 * Real.pi) * C, x0, hc', by positivity, hx0, fun x δ hx hδ hδ1 => ?_⟩
  have hx1 : 1 ≤ x := le_trans hx0 hx
  have hx0' : 0 < x := by linarith
  have ha0 : chiLamPNT χ 0 = 0 := by simp [chiLamPNT]
  have hsum : Summable (fun n => ‖LSeries.term (chiLamPNT χ) (2 : ℂ) n‖) := by
    have hv := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hv
    refine LSeries.norm_term_le _ ?_
    have := pe_chiLam_norm χ n
    simpa [Complex.norm_real, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using this
  rw [pec_sum_eq (chiLamPNT χ) ha0 hsum hδ hδ1 hx0', norm_smul, Real.norm_of_nonneg (by positivity)]
  have heq : (∫ t : ℝ, LSeries (chiLamPNT χ) (vkLine 2 t) * vkK δ x (vkLine 2 t)) =
      ∫ t : ℝ, vkK δ x (vkLine 2 t) * (fun z => -deriv f z / f z) (vkLine 2 t) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hre : 1 < (vkLine 2 t).re := by rw [vkLine_re]; norm_num
    show LSeries (chiLamPNT χ) (vkLine 2 t) * vkK δ x (vkLine 2 t) =
      vkK δ x (vkLine 2 t) * (-deriv f (vkLine 2 t) / f (vkLine 2 t))
    rw [neg_div, hfdef, pe_chi_logDeriv χ hre, neg_neg, mul_comm]
  rw [heq]
  have := hmain x δ hx hδ hδ1
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, vkK δ x (vkLine 2 t) * (fun z => -deriv f z / f z) (vkLine 2 t)‖
      ≤ 1 / (2 * Real.pi) * (C * x * δ ^ (-(1 : ℝ)) * Real.exp (-(2 * c' * Real.sqrt (Real.log x)))) := by
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **The prime number theorem for `ψ(x, χ)` with error term, from the region and the low-zero gap.** -/
theorem pntChi_of_region (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (c δ : ℝ) (hc : 0 < c)
    (hδ : 0 < δ) (hZ : ZeroFreeRegionChi χ c)
    (hL : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → |ρ.im| < 2 → ρ.re ≤ 1 - δ) :
    ∃ c' C : ℝ, 0 < c' ∧ ∀ n : ℕ, 2 ≤ n →
      ‖psiChiPNT χ n‖ ≤ C * n * Real.exp (-c' * Real.sqrt (Real.log n)) := by
  obtain ⟨c₀, C₀, x0, hc₀, hC₀, hx0, hB⟩ := pe_chi_smoothed χ hχ c δ hc hδ hZ hL
  set e : ℝ := min c₀ 1 with he
  have he0 : 0 < e := lt_min hc₀ one_pos
  have hec : e ≤ c₀ := min_le_left _ _
  have he1 : e ≤ 1 := min_le_right _ _
  set X : ℝ := 3 * x0 with hX
  have hX3 : 3 ≤ X := by linarith
  set m0 : ℝ := Real.exp (-(e / 2 * Real.sqrt (Real.log X))) with hm0def
  have hm0 : 0 < m0 := Real.exp_pos _
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  set Csmall : ℝ := Real.log X / m0 with hCs
  have hCs0 : 0 ≤ Csmall := by positivity
  set Cbig : ℝ := C₀ + (8 / e ^ 2 + 1) with hCb
  have hCb0 : 0 ≤ Cbig := by positivity
  refine ⟨e / 2, Cbig + Csmall, by positivity, fun n hn => ?_⟩
  have hpsi : psiChiPNT χ n = ∑ k ∈ Finset.Icc 1 n, chiLamPNT χ k := rfl
  set Nn : ℝ := (n : ℝ) with hNdef
  have hN2 : 2 ≤ Nn := by rw [hNdef]; exact_mod_cast hn
  have hN0 : 0 < Nn := by linarith
  have hn1 : 1 ≤ n := by omega
  set u : ℝ := Real.sqrt (Real.log Nn) with hudef
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  set E2 : ℝ := Real.exp (-(e / 2 * u)) with hE2def
  have hE20 : 0 < E2 := Real.exp_pos _
  have hgoal : Real.exp (-(e / 2) * Real.sqrt (Real.log Nn)) = E2 := by rw [hE2def, hudef]; ring_nf
  rw [hgoal]
  have hnorm_le : ‖∑ k ∈ Finset.Icc 1 n, chiLamPNT χ k‖ ≤ Nn * Real.log Nn :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => pe_chiLam_norm χ k).trans (pe_psi_le n))
  have hsplit : (Cbig + Csmall) * Nn * E2 = Cbig * (Nn * E2) + Csmall * (Nn * E2) := by ring
  have hNE : 0 ≤ Nn * E2 := by positivity
  rw [hpsi, hsplit]
  by_cases hbig : X ≤ Nn
  · have hN3 : 3 ≤ Nn := by linarith
    have hL1 : 1 ≤ Real.log Nn := pe_one_le_log hN3
    set E : ℝ := Real.exp (-(e * u)) with hEdef
    have hE0 : 0 < E := Real.exp_pos _
    have hδ1 : E ≤ 1 := by rw [hEdef]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hδinv : E ^ (-(1 : ℝ)) = Real.exp (e * u) := by
      rw [Real.rpow_neg_one, hEdef, Real.exp_neg, inv_inv]
    have hsm := hB Nn E (by linarith) hE0 hδ1
    have hb1 : C₀ * Nn * E ^ (-(1 : ℝ)) * Real.exp (-(2 * c₀ * Real.sqrt (Real.log Nn))) ≤ C₀ * (Nn * E2) := by
      rw [hδinv, ← hudef, mul_assoc C₀ Nn, mul_assoc C₀ (Nn * _), mul_assoc Nn]
      gcongr
      rw [← Real.exp_add, hE2def]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hun := pec_unsmooth (chiLamPNT χ) (by simp [chiLamPNT]) (pe_chiLam_norm χ) hE0 hδ1 hn1
    have hlog2 : Real.log (2 * Nn) ≤ u ^ 2 + 1 := by
      rw [Real.log_mul (by norm_num) hN0.ne', hudef, Real.sq_sqrt (by linarith)]
      have := Real.log_two_lt_d9; linarith
    have hpoly := pe_poly_exp he0 hu0
    have hb2 : E * Nn * Real.log (2 * Nn) ≤ (8 / e ^ 2 + 1) * (Nn * E2) := by
      have h1 : E * Nn * Real.log (2 * Nn) ≤ Nn * ((u ^ 2 + 1) * E) := by
        have : 0 ≤ E * Nn := by positivity
        calc E * Nn * Real.log (2 * Nn) ≤ E * Nn * (u ^ 2 + 1) := by gcongr
          _ = _ := by ring
      have h2 : Nn * ((u ^ 2 + 1) * E) ≤ Nn * ((8 / e ^ 2 + 1) * E2) := by
        gcongr
      linarith
    have htri : ‖∑ k ∈ Finset.Icc 1 n, chiLamPNT χ k‖ ≤
        ‖∑' k : ℕ, chiLamPNT χ k * ((vkW E (k / Nn) : ℝ) : ℂ)‖ + E * Nn * Real.log (2 * Nn) := by
      have := norm_sub_norm_le (∑' k : ℕ, chiLamPNT χ k * ((vkW E (k / Nn) : ℝ) : ℂ))
        (∑ k ∈ Finset.Icc 1 n, chiLamPNT χ k)
      have h2 := norm_sub_rev (∑' k : ℕ, chiLamPNT χ k * ((vkW E (k / Nn) : ℝ) : ℂ))
        (∑ k ∈ Finset.Icc 1 n, chiLamPNT χ k)
      have h3 := norm_sub_norm_le (∑ k ∈ Finset.Icc 1 n, chiLamPNT χ k)
        (∑' k : ℕ, chiLamPNT χ k * ((vkW E (k / Nn) : ℝ) : ℂ))
      linarith
    have hCs' : 0 ≤ Csmall * (Nn * E2) := by positivity
    have hCbig : Cbig * (Nn * E2) = C₀ * (Nn * E2) + (8 / e ^ 2 + 1) * (Nn * E2) := by rw [hCb]; ring
    rw [hCbig]
    linarith
  · push Not at hbig
    have hlogN : Real.log Nn ≤ Real.log X := Real.log_le_log hN0 hbig.le
    have hEm : m0 ≤ E2 := by
      rw [hm0def, hE2def]; apply Real.exp_le_exp.mpr
      have : u ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt hlogN
      nlinarith
    have h1 : Nn * Real.log Nn ≤ Nn * Real.log X := by gcongr
    have h2 : Nn * Real.log X ≤ Csmall * (Nn * E2) := by
      rw [hCs, div_mul_eq_mul_div, le_div_iff₀ hm0]
      have := mul_le_mul_of_nonneg_left hEm (by positivity : (0 : ℝ) ≤ Nn * Real.log X)
      nlinarith
    have hCbNE : 0 ≤ Cbig * (Nn * E2) := by positivity
    linarith

/-- The low zeros `|Im ρ| < 2` of `L(s, χ)`, `χ ≠ 1`, stay a fixed distance from `Re s = 1`. -/
theorem lowZerosChi (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → |ρ.im| < 2 → ρ.re ≤ 1 - δ :=
  pe_lowZeros _ (DirichletCharacter.differentiable_LFunction hχ).continuous fun _ hs =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs

/-- **The prime number theorem for `ψ(x, χ)` with error term**, every `χ ≠ 1`, unconditional. -/
theorem pntChi_error (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ c' C : ℝ, 0 < c' ∧ ∀ n : ℕ, 2 ≤ n →
      ‖psiChiPNT χ n‖ ≤ C * n * Real.exp (-c' * Real.sqrt (Real.log n)) := by
  obtain ⟨c, hc, hZ⟩ := zeroFreeRegionChi_exists χ hχ
  obtain ⟨δ, hδ, hL⟩ := lowZerosChi χ hχ
  exact pntChi_of_region χ hχ c δ hc hδ hZ hL

end Chi

end AST.LEFM.RH
