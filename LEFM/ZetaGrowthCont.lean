import AST.ZetaGrowth
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination

/-!
# AST.LEFM — `ζ` grows at most linearly in the strip (version 27, part 2)

With `g_n` from `ZetaGrowth.lean`, `Z(s) = 1/(s−1) + Σ_{n≥1} g_n(s)` (`zetaCont`) is complex differentiable on
`Re s > 1/2`, `s ≠ 1`. For `Re s > 1` it equals `ζ(s)` (`zeta_eq_inv_add_zgSeries`: the partial sums telescope),
so by the identity theorem on two convex regions it equals `ζ(s)` on all of `Re s > 1/2`, `s ≠ 1`
(`zeta_eq_zetaCont`). The term bound then gives

* `riemannZeta_norm_le`: `‖ζ(s)‖ ≤ 1/‖s−1‖ + K‖s‖` for `Re s > 1/2`, `s ≠ 1`, `K = Σ_n (n+1)^{−3/2}`;
* `zeta_growth_strip`: `‖ζ(σ+it)‖ ≤ C|t|` for `1/2 < σ ≤ 2`, `|t| ≥ 1`.

This is step 1 of the converse RH ⟹ `ψ(x) = x + O(x^{1/2+ε})` (see `Blueprint/VonKochBlueprint.lean`).
-/

namespace AST.LEFM.RH

open Filter Topology

/-- `ζ` for `Re s > 1` as a sum: `ζ(s) = 1/(s−1) + Σ_{n≥1} g_n(s)`. -/
theorem zeta_eq_inv_add_zgSeries {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + ∑' n : ℕ, zgTerm (n + 1) s := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  have hr1 : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  -- the Dirichlet series of ζ, with real bases
  have hsumz : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) := by
    apply Summable.of_norm
    have hfun : (fun n : ℕ => ‖(((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)‖)
        = fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
      funext n
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    rw [hfun]
    have h : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) := Real.summable_nat_rpow.mpr (by linarith)
    first
      | exact h.comp_injective (add_left_injective 1)
      | exact (summable_nat_add_iff 1).mpr h
  have hzeta : riemannZeta s = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    congr 1
    funext n
    rw [Complex.cpow_neg, one_div]
    first
      | (push_cast; done)
      | (push_cast; rfl)
      | norm_cast
      | simp
  -- the series of the g's
  have hsumg : Summable (fun n : ℕ => zgTerm (n + 1) s) :=
    Summable.of_norm_bounded (summable_shift_rpow.mul_left ‖s‖)
      (fun n => zgTerm_norm_le_half n s hs1 (by linarith))
  -- partial sums telescope
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M, zgTerm (n + 1) s
      = ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)
        - (((((M + 1 : ℕ) : ℝ) : ℂ)) ^ (-s + 1) - 1) / (-s + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [zgTerm]
      push_cast
      ring
  -- the remainder term tends to 0
  have hP : Tendsto (fun M : ℕ => (((M + 1 : ℕ) : ℝ) : ℂ) ^ (-s + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine hlim.congr (fun M => ?_)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re]
    ring
  have hC : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)
      - (((((M + 1 : ℕ) : ℝ) : ℂ)) ^ (-s + 1) - 1) / (-s + 1)) atTop
      (𝓝 ((∑' n : ℕ, (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) - (0 - 1) / (-s + 1))) :=
    hsumz.hasSum.tendsto_sum_nat.sub ((hP.sub_const 1).div_const (-s + 1))
  have hA := hsumg.hasSum.tendsto_sum_nat
  have hlimg : ∑' n : ℕ, zgTerm (n + 1) s
      = (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) - (0 - 1) / (-s + 1) :=
    tendsto_nhds_unique (hA.congr hpart) hC
  have hk : (1 : ℂ) / (s - 1) = (0 - 1) / (-s + 1) := by
    first
      | (rw [div_eq_div_iff hs1' hr1]; ring)
      | (field_simp; ring)
      | field_simp
  rw [hzeta, hlimg, hk]
  ring

/-- The continuation `Z(s) = 1/(s−1) + Σ_{n≥1} g_n(s)`. -/
noncomputable def zetaCont (s : ℂ) : ℂ := 1 / (s - 1) + ∑' n : ℕ, zgTerm (n + 1) s

theorem zetaCont_differentiableAt {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ zetaCont s := by
  show DifferentiableAt ℂ (fun z : ℂ => 1 / (z - 1) + ∑' n : ℕ, zgTerm (n + 1) z) s
  exact ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1)).add
    (zgSeries_differentiableAt hs hs1)

/-- Upper region: `Re s > 1/2`, `Im s > Re s − 1`. -/
def zgUp : Set ℂ := {s | 1 / 2 < s.re ∧ s.re - 1 < s.im}

/-- Lower region: `Re s > 1/2`, `−Im s > Re s − 1`. -/
def zgDown : Set ℂ := {s | 1 / 2 < s.re ∧ s.re - 1 < -s.im}

theorem isOpen_zgUp : IsOpen zgUp := by
  show IsOpen ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s.re - 1 < s.im})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.sub continuous_const) Complex.continuous_im)

theorem isOpen_zgDown : IsOpen zgDown := by
  show IsOpen ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s.re - 1 < -s.im})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.sub continuous_const) Complex.continuous_im.neg)

theorem zg_convex_comb_pos {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
  rcases ha.eq_or_lt with h | h
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1]
    linarith
  · have h1 := mul_pos h hu
    have h2 := mul_nonneg hb hv.le
    linarith

theorem convex_zgUp : Convex ℝ zgUp := by
  intro x hx y hy a b ha hb hab
  simp only [zgUp, Set.mem_setOf_eq] at hx hy ⊢
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have e2 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [e1, e2]
  constructor
  · have := zg_convex_comb_pos ha hb hab (by linarith [hx.1] : 0 < x.re - 1 / 2)
      (by linarith [hy.1] : 0 < y.re - 1 / 2)
    linarith
  · have := zg_convex_comb_pos ha hb hab (by linarith [hx.2] : 0 < x.im - (x.re - 1))
      (by linarith [hy.2] : 0 < y.im - (y.re - 1))
    linarith

theorem convex_zgDown : Convex ℝ zgDown := by
  intro x hx y hy a b ha hb hab
  simp only [zgDown, Set.mem_setOf_eq] at hx hy ⊢
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have e2 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [e1, e2]
  constructor
  · have := zg_convex_comb_pos ha hb hab (by linarith [hx.1] : 0 < x.re - 1 / 2)
      (by linarith [hy.1] : 0 < y.re - 1 / 2)
    linarith
  · have := zg_convex_comb_pos ha hb hab (by linarith [hx.2] : 0 < -x.im - (x.re - 1))
      (by linarith [hy.2] : 0 < -y.im - (y.re - 1))
    linarith

/-- On a preconnected open `U ⊆ {Re s > 1/2, s ≠ 1}` that reaches `Re s > 1`, `ζ = Z`. -/
theorem zeta_eq_zetaCont_on {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUsub : ∀ z ∈ U, 1 / 2 < z.re ∧ z ≠ 1) {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀ : 1 < z₀.re) :
    ∀ z ∈ U, riemannZeta z = zetaCont z := by
  have hζ : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (differentiableAt_riemannZeta (hUsub w hw).2).differentiableWithinAt) hUo
  have hF : AnalyticOnNhd ℂ zetaCont U :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (zetaCont_differentiableAt (hUsub w hw).1 (hUsub w hw).2).differentiableWithinAt) hUo
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : riemannZeta =ᶠ[𝓝 z₀] zetaCont := by
    filter_upwards [hopen.mem_nhds (show z₀ ∈ {w : ℂ | 1 < w.re} from hz₀)] with w hw
    exact zeta_eq_inv_add_zgSeries hw
  intro z hz
  exact hζ.eqOn_of_preconnected_of_eventuallyEq hF hUc hz₀U hev hz

/-- **The continuation**: `ζ(s) = 1/(s−1) + Σ_{n≥1} g_n(s)` for `Re s > 1/2`, `s ≠ 1`. -/
theorem zeta_eq_zetaCont {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s = zetaCont s := by
  by_cases h1 : 1 < s.re
  · exact zeta_eq_inv_add_zgSeries h1
  push_neg at h1
  have hUsub : ∀ z ∈ zgUp, 1 / 2 < z.re ∧ z ≠ 1 := by
    intro z hz
    have hz' : 1 / 2 < z.re ∧ z.re - 1 < z.im := hz
    refine ⟨hz'.1, fun h => ?_⟩
    rw [h] at hz'
    norm_num at hz'
  have hDsub : ∀ z ∈ zgDown, 1 / 2 < z.re ∧ z ≠ 1 := by
    intro z hz
    have hz' : 1 / 2 < z.re ∧ z.re - 1 < -z.im := hz
    refine ⟨hz'.1, fun h => ?_⟩
    rw [h] at hz'
    norm_num at hz'
  have hzU : (⟨3, 3⟩ : ℂ) ∈ zgUp := by
    show 1 / 2 < (3 : ℝ) ∧ (3 : ℝ) - 1 < 3
    norm_num
  have hzD : (⟨3, -3⟩ : ℂ) ∈ zgDown := by
    show 1 / 2 < (3 : ℝ) ∧ (3 : ℝ) - 1 < -(-3)
    norm_num
  rcases le_or_gt 0 s.im with him | him
  · have hup : s.re - 1 < s.im := by
      by_contra hc
      push_neg at hc
      have hre : s.re = 1 := by linarith
      have hima : s.im = 0 := by linarith
      exact hs1 (Complex.ext (by simpa using hre) (by simpa using hima))
    exact zeta_eq_zetaCont_on isOpen_zgUp convex_zgUp.isPreconnected hUsub hzU
      (show (1 : ℝ) < 3 by norm_num) s (show s ∈ zgUp from (⟨hs, hup⟩ : 1 / 2 < s.re ∧ s.re - 1 < s.im))
  · have hdn : s.re - 1 < -s.im := by linarith
    exact zeta_eq_zetaCont_on isOpen_zgDown convex_zgDown.isPreconnected hDsub hzD
      (show (1 : ℝ) < 3 by norm_num) s (show s ∈ zgDown from (⟨hs, hdn⟩ : 1 / 2 < s.re ∧ s.re - 1 < -s.im))

/-- `‖Z(s)‖ ≤ 1/‖s−1‖ + K‖s‖` for `Re s ≥ 1/2`, `s ≠ 1`. -/
theorem zetaCont_norm_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1) :
    ‖zetaCont s‖ ≤ 1 / ‖s - 1‖ + ‖s‖ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
  show ‖1 / (s - 1) + ∑' n : ℕ, zgTerm (n + 1) s‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_of_eq (by rw [norm_div, norm_one])
  · exact tsum_of_norm_bounded (summable_shift_rpow.hasSum.mul_left ‖s‖)
      (fun n => zgTerm_norm_le_half n s hs1 hs)

/-- **`ζ` in the strip**: `‖ζ(s)‖ ≤ 1/‖s−1‖ + K‖s‖` for `Re s > 1/2`, `s ≠ 1`. -/
theorem riemannZeta_norm_le {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + ‖s‖ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
  rw [zeta_eq_zetaCont hs hs1]
  exact zetaCont_norm_le hs.le hs1

/-- **Step 1 of the converse**: `ζ` grows at most linearly in `t` on `1/2 < σ ≤ 2`, `|t| ≥ 1`. -/
theorem zeta_growth_strip : ∃ C : ℝ, ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * |s.im| := by
  have hK : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) :=
    tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  refine ⟨1 + 3 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2), fun s h1 h2 h3 => ?_⟩
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at h3
  have hb := riemannZeta_norm_le h1 hs1
  have hn1 : |s.im| ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simpa using this
  have hre : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, h2⟩
  have hns : ‖s‖ ≤ 3 * |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    linarith
  have hpos : 0 < ‖s - 1‖ := by linarith
  have hinv : 1 / ‖s - 1‖ ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have hmul : ‖s‖ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)
      ≤ 3 * |s.im| * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hns hK
  nlinarith [hb, hinv, hmul, h3, hK, abs_nonneg s.im]

end AST.LEFM.RH
