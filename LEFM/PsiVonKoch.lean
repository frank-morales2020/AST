import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# AST.LEFM — steps 3 and 4 of the converse: `ζ'/ζ` small ⟹ `ψ(x) = x + O(x^{1/2+ε})` (version 29)

Mathlib only. If `ζ` has no zero on `Re s > 1/2` and `ζ'/ζ(s) = O(|t|^ε)` on `1/2 + ε ≤ σ ≤ 2`, `|t| ≥ 2`, for every
`ε > 0`, then `|ψ(n) − n| ≤ C_ε n^{1/2+ε}` (`vk_psi_bound`).

* `vkW δ`: the weight `((1+δ−t)_+ − (1−t)_+)/δ`; its Mellin transform `vkPhi δ s = ((1+δ)^{s+1} − 1)/(δ s (s+1))`
  (`vk_mellin_W`) and the bound `‖vkPhi δ s‖ ≤ 576 δ^{−θ} (1+|t|)^{−1−θ}` (`vkPhi_norm_le`).
* `vkZ = (s−1)ζ(s)`, entire (`vkZ_differentiable`); `vkA = −vkZ'/vkZ = −ζ'/ζ − 1/(s−1)` (`vkA_eq`).
* Mathlib's Mellin inversion (`vkW_inversion`), summed against `Λ` (`vk_sum_eq`) and integrated over `u > 1`
  (`vk_int_eq`, Fubini): `Σ Λ(n) φ(n/x) − ∫_{u>1} φ(u/x) du = (1/2π) ∫ x^s Φ(s) A(s) dt` on `Re s = 2` (`vk_diff_eq`).
* Cauchy's theorem on rectangles moves the line to `Re s = 1/2 + ε` (`vk_shift`); the bound there
  (`vk_smoothed_bound`); the weight removed with `δ = n^{−1/2}` (`vk_psi_le_S`, `vk_S_le_psi`, `vk_I_ge`, `vk_I_le`).
-/

open Complex MeasureTheory Filter Topology Set

namespace AST.LEFM.RH

/-- The vertical line `Re s = σ`. -/
noncomputable def vkLine (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I

theorem vkLine_re (σ t : ℝ) : (vkLine σ t).re = σ := by simp [vkLine]
theorem vkLine_im (σ t : ℝ) : (vkLine σ t).im = t := by simp [vkLine]

theorem vk_tendsto_one_add_rpow_neg {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (1 + (n : ℝ)) ^ (-r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hr).comp h1

/-- **Contour shift on a strip.** If `f` is holomorphic on the closed strip `a ≤ Re s ≤ b` and decays like
`(1 + |Im s|)^{-r}`, `r > 1`, uniformly there, its integrals over the two vertical lines agree. -/
theorem vk_shift (f : ℂ → ℂ) {a b K r : ℝ} (hab : a ≤ b) (hr : 1 < r)
    (hd : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hK : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ K * (1 + |s.im|) ^ (-r)) :
    ∫ t : ℝ, f (vkLine a t) = ∫ t : ℝ, f (vkLine b t) := by
  have hr0 : 0 < r := by linarith
  have hdom : Integrable (fun t : ℝ => K * (1 + |t|) ^ (-r)) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
    simpa [Real.norm_eq_abs] using this.const_mul K
  have hcont : ∀ σ, a ≤ σ → σ ≤ b → Continuous (fun t : ℝ => f (vkLine σ t)) := by
    intro σ h1 h2
    have hl : Continuous (fun t : ℝ => vkLine σ t) := by unfold vkLine; fun_prop
    refine (hd.continuousOn).comp_continuous hl ?_
    intro t
    simp only [Set.mem_ofPred_eq, vkLine_re]
    exact ⟨h1, h2⟩
  have hint : ∀ σ, a ≤ σ → σ ≤ b → Integrable (fun t : ℝ => f (vkLine σ t)) := by
    intro σ h1 h2
    refine hdom.mono' (hcont σ h1 h2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have := hK (vkLine σ t) (by rw [vkLine_re]; exact h1) (by rw [vkLine_re]; exact h2)
    rwa [vkLine_im] at this
  -- the rectangle with corners a - nI, b + nI
  have hrect : ∀ n : ℕ,
      (∫ x : ℝ in a..b, f (x + (-(n : ℝ)) * I)) - (∫ x : ℝ in a..b, f (x + (n : ℝ) * I)) +
        I • (∫ y : ℝ in (-(n : ℝ))..(n : ℝ), f (vkLine b y)) -
        I • (∫ y : ℝ in (-(n : ℝ))..(n : ℝ), f (vkLine a y)) = 0 := by
    intro n
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f ((a : ℂ) - (n : ℂ) * I)
      ((b : ℂ) + (n : ℂ) * I) ?_
    · simpa [vkLine] using h
    · refine hd.mono ?_
      intro s hs
      rw [mem_reProdIm] at hs
      simp only [sub_re, ofReal_re, mul_re, natCast_re, I_re, mul_zero, natCast_im, I_im, mul_one,
        sub_zero, add_re, add_zero] at hs
      obtain ⟨h1, _⟩ := hs
      rw [Set.uIcc_of_le hab] at h1
      exact ⟨h1.1, h1.2⟩
  have hhor : ∀ c : ℕ → ℝ, (∀ n : ℕ, |c n| = n) →
      Tendsto (fun n : ℕ => ∫ x : ℝ in a..b, f (x + (c n) * I)) atTop (𝓝 0) := by
    intro c hc
    have hb : ∀ n : ℕ, ‖∫ x : ℝ in a..b, f (x + (c n) * I)‖ ≤ (K * (1 + (n : ℝ)) ^ (-r)) * |b - a| := by
      intro n
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have := hK ((x : ℂ) + (c n : ℂ) * I) (by simp; exact hx.1.le) (by simp; exact hx.2)
      simpa [hc n] using this
    have ht : Tendsto (fun n : ℕ => (K * (1 + (n : ℝ)) ^ (-r)) * |b - a|) atTop (𝓝 0) := by
      have := ((vk_tendsto_one_add_rpow_neg hr0).const_mul K).mul_const |b - a|
      simpa using this
    exact squeeze_zero_norm hb ht
  have hA := hhor (fun n => -(n : ℝ)) (fun n => by simp)
  have hB := hhor (fun n => (n : ℝ)) (fun n => by simp)
  have hVb : Tendsto (fun n : ℕ => ∫ y : ℝ in (-(n : ℝ))..(n : ℝ), f (vkLine b y)) atTop
      (𝓝 (∫ t : ℝ, f (vkLine b t))) :=
    intervalIntegral_tendsto_integral (hint b hab le_rfl)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hVa : Tendsto (fun n : ℕ => ∫ y : ℝ in (-(n : ℝ))..(n : ℝ), f (vkLine a y)) atTop
      (𝓝 (∫ t : ℝ, f (vkLine a t))) :=
    intervalIntegral_tendsto_integral (hint a le_rfl hab)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlim := ((hA.sub hB).add (hVb.const_smul I)).sub (hVa.const_smul I)
  have hzero : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop
      (𝓝 ((0 - 0 + I • ∫ t : ℝ, f (vkLine b t)) - I • ∫ t : ℝ, f (vkLine a t))) := by
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    have := hrect n
    push_cast at this ⊢
    exact this
  have h0 := tendsto_nhds_unique tendsto_const_nhds hzero
  have hI : I * ((∫ t : ℝ, f (vkLine b t)) - ∫ t : ℝ, f (vkLine a t)) = 0 := by
    rw [mul_sub]; simpa [smul_eq_mul] using h0.symm
  rcases mul_eq_zero.mp hI with h | h
  · exact absurd h I_ne_zero
  · exact (sub_eq_zero.mp h).symm

/-- The ramp `(a - t)_+`. -/
noncomputable def vkRamp (a t : ℝ) : ℝ := max (a - t) 0

/-- The weight `φ_δ = ((1+δ-t)_+ - (1-t)_+)/δ`: `1` on `t ≤ 1`, linear down to `0` at `1 + δ`, `0` after. -/
noncomputable def vkW (δ t : ℝ) : ℝ := (vkRamp (1 + δ) t - vkRamp 1 t) / δ

/-- Its Mellin transform: `Φ_δ(s) = ((1+δ)^{s+1} - 1)/(δ s (s+1))`. -/
noncomputable def vkPhi (δ : ℝ) (s : ℂ) : ℂ := (((1 + δ : ℝ) : ℂ) ^ (s + 1) - 1) / ((δ : ℂ) * s * (s + 1))

theorem vkRamp_continuous (a : ℝ) : Continuous (vkRamp a) := by unfold vkRamp; fun_prop

theorem vkW_continuous (δ : ℝ) : Continuous (vkW δ) := by
  unfold vkW; exact ((vkRamp_continuous _).sub (vkRamp_continuous _)).div_const _

theorem vkW_eq_one {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 1) : vkW δ t = 1 := by
  unfold vkW vkRamp
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  field_simp; ring

theorem vkW_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : 1 + δ ≤ t) : vkW δ t = 0 := by
  unfold vkW vkRamp
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  simp

theorem vkW_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ vkW δ t := by
  unfold vkW vkRamp
  apply div_nonneg _ hδ.le
  rcases le_total (1 - t) 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h, max_eq_left (by linarith)]; linarith

theorem vkW_le_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : vkW δ t ≤ 1 := by
  unfold vkW vkRamp
  rw [div_le_one hδ]
  rcases le_total (1 + δ - t) 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; linarith
  · rw [max_eq_left h]
    rcases le_total (1 - t) 0 with h' | h'
    · rw [max_eq_right h']; linarith
    · rw [max_eq_left h']; linarith

/-- `t^{s-1} t = t^s` on `t ≥ 0` (also at `0`), for `s ≠ 0`. -/
theorem vk_cpow_sub_one_mul {s : ℂ} (hs : s ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    (t : ℂ) ^ (s - 1) * (t : ℂ) = (t : ℂ) ^ s := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp [zero_cpow hs]
  · have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [cpow_sub _ _ h0, cpow_one, div_mul_cancel₀ _ h0]

theorem vk_ramp_integrableOn {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((vkRamp a t : ℝ) : ℂ)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s - 1)) volume 0 a :=
      intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
    have h2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((vkRamp a t : ℝ) : ℂ)) volume 0 a :=
      h1.mul_continuousOn (Complex.continuous_ofReal.comp (vkRamp_continuous a)).continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le] at h2
    simpa [smul_eq_mul] using h2
  · refine (integrableOn_zero).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have : vkRamp a t = 0 := by unfold vkRamp; rw [max_eq_right]; linarith [mem_Ioi.mp ht]
    simp [this]

theorem vk_mellin_ramp {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t => ((vkRamp a t : ℝ) : ℂ)) s = (a : ℂ) ^ (s + 1) / (s * (s + 1)) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self (s := Ioc 0 a)]
  swap
  · intro t ht
    have : vkRamp a t = 0 := by
      unfold vkRamp; rw [max_eq_right]
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
      linarith [ht.2 ht.1]
    simp [this]
  rw [← intervalIntegral.integral_of_le ha.le]
  have hcongr : ∀ t ∈ uIcc 0 a, (t : ℂ) ^ (s - 1) • ((vkRamp a t : ℝ) : ℂ)
      = (a : ℂ) * (t : ℂ) ^ (s - 1) - (t : ℂ) ^ s := by
    intro t ht
    rw [uIcc_of_le ha.le] at ht
    have : vkRamp a t = a - t := by unfold vkRamp; rw [max_eq_left]; linarith [ht.2]
    rw [this, smul_eq_mul, ← vk_cpow_sub_one_mul hs0 t ht.1]
    push_cast; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hi1 : IntervalIntegrable (fun t : ℝ => (a : ℂ) * (t : ℂ) ^ (s - 1)) volume 0 a :=
    (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).const_mul _
  have hi2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ s) volume 0 a :=
    intervalIntegral.intervalIntegrable_cpow' (by linarith)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    integral_cpow (Or.inl (by simp; linarith)), integral_cpow (Or.inl (by linarith))]
  have hz1 : ((0 : ℝ) : ℂ) ^ (s - 1 + 1) = 0 := by simp [zero_cpow hs0]
  have hz2 : ((0 : ℝ) : ℂ) ^ (s + 1) = 0 := by simp [zero_cpow hs1]
  rw [hz1, hz2, sub_add_cancel, cpow_add _ _ ha0, cpow_one]
  field_simp
  ring

theorem vk_mellin_W {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t => ((vkW δ t : ℝ) : ℂ)) s = vkPhi δ s := by
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 := vk_ramp_integrableOn (a := 1 + δ) (by linarith) hs
  have h2 := vk_ramp_integrableOn (a := 1) one_pos hs
  have hfun : (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((vkW δ t : ℝ) : ℂ)) =
      fun t : ℝ => (1 / (δ : ℂ)) * ((t : ℂ) ^ (s - 1) • ((vkRamp (1 + δ) t : ℝ) : ℂ) -
        (t : ℂ) ^ (s - 1) • ((vkRamp 1 t : ℝ) : ℂ)) := by
    funext t; unfold vkW; simp only [smul_eq_mul]; push_cast; field_simp
  unfold mellin
  rw [hfun, integral_const_mul, integral_sub h1 h2]
  have e1 := vk_mellin_ramp (a := 1 + δ) (by linarith) hs
  have e2 := vk_mellin_ramp (a := 1) one_pos hs
  unfold mellin at e1 e2
  rw [e1, e2]
  unfold vkPhi
  push_cast
  simp only [one_cpow]
  field_simp

/-- `x ≤ A`, `x ≤ B` ⟹ `x ≤ A^θ B^{1-θ}`. -/
theorem vk_interp {x A B θ : ℝ} (hx : 0 ≤ x) (hA : x ≤ A) (hB : x ≤ B) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    x ≤ A ^ θ * B ^ (1 - θ) := by
  have hxx : x = x ^ θ * x ^ (1 - θ) := by
    rw [← Real.rpow_add' hx (by norm_num), add_sub_cancel, Real.rpow_one]
  calc x = x ^ θ * x ^ (1 - θ) := hxx
    _ ≤ A ^ θ * B ^ (1 - θ) :=
      mul_le_mul (Real.rpow_le_rpow hx hA h0) (Real.rpow_le_rpow hx hB (by linarith))
        (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans hA) _)

/-- `‖e^{w} − 1‖ ≤ 8 ‖w‖` when `Re w ≤ log 8`, `Re w ≥ 0`. -/
theorem vk_exp_sub_one_le (w : ℂ) (h0 : 0 ≤ w.re) (h8 : Real.exp w.re ≤ 8) :
    ‖Complex.exp w - 1‖ ≤ 8 * ‖w‖ := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun τ : ℝ => Complex.exp ((τ : ℂ) * w))
      (w * Complex.exp ((x : ℂ) * w)) (Icc 0 1) x := by
    intro x _
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * w) w x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const w
    exact h1.cexp.hasDerivWithinAt.congr_deriv (by ring)
  have hb : ∀ x ∈ Ico (0 : ℝ) 1, ‖w * Complex.exp ((x : ℂ) * w)‖ ≤ ‖w‖ * 8 := by
    intro x hx
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have : ((x : ℂ) * w).re = x * w.re := by simp
    rw [this]
    refine le_trans (Real.exp_le_exp.mpr ?_) h8
    have := hx.2.le
    nlinarith [hx.1]
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  simpa [mul_comm] using this

theorem vkPhi_norm_le {δ θ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {s : ℂ}
    (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖vkPhi δ s‖ ≤ 576 * δ ^ (-θ) * (1 + |s.im|) ^ (-(1 + θ)) := by
  set u := 1 + |s.im| with hu
  have hu1 : 1 ≤ u := by have := abs_nonneg s.im; linarith
  have hu0 : 0 < u := by linarith
  -- lower bounds for ‖s‖, ‖s + 1‖
  have hs : u / 4 ≤ ‖s‖ := by
    have a1 := Complex.abs_re_le_norm s
    have a2 := Complex.abs_im_le_norm s
    have : (1 : ℝ) / 2 ≤ |s.re| := by rw [abs_of_pos (by linarith)]; exact h1
    linarith
  have hs1 : u / 2 ≤ ‖s + 1‖ := by
    have a1 := Complex.abs_re_le_norm (s + 1)
    have a2 := Complex.abs_im_le_norm (s + 1)
    have hr : (s + 1).re = s.re + 1 := by simp
    have hi : (s + 1).im = s.im := by simp
    rw [hr, abs_of_pos (by linarith)] at a1
    rw [hi] at a2
    linarith
  have hsn : 0 < ‖s‖ := by linarith [div_pos hu0 (by norm_num : (0:ℝ) < 4)]
  have hs1n : 0 < ‖s + 1‖ := by linarith [div_pos hu0 (by norm_num : (0:ℝ) < 2)]
  -- the numerator
  set L := Real.log (1 + δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLδ : L ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + δ by linarith); linarith
  have hcp : (((1 + δ : ℝ) : ℂ) ^ (s + 1)) = Complex.exp ((L : ℂ) * (s + 1)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show (1 + δ : ℝ) ≠ 0 by linarith)),
      ← Complex.ofReal_log (by linarith)]
  set N := ((1 + δ : ℝ) : ℂ) ^ (s + 1) - 1 with hN
  have hre : ((L : ℂ) * (s + 1)).re = L * (s.re + 1) := by simp
  have hexp : Real.exp (L * (s.re + 1)) ≤ 8 := by
    have : L * (s.re + 1) ≤ L * 3 := mul_le_mul_of_nonneg_left (by linarith) hL0
    calc Real.exp (L * (s.re + 1)) ≤ Real.exp (L * 3) := Real.exp_le_exp.mpr this
      _ = (1 + δ) ^ 3 := by
          rw [hL, mul_comm, ← Real.log_rpow (by linarith), Real.exp_log (by positivity)]
          norm_num
      _ ≤ 2 ^ 3 := by gcongr; linarith
      _ = 8 := by norm_num
  have hNa : ‖N‖ ≤ 8 * δ * ‖s + 1‖ := by
    rw [hN, hcp]
    have := vk_exp_sub_one_le ((L : ℂ) * (s + 1)) (by rw [hre]; positivity) (by rw [hre]; exact hexp)
    calc _ ≤ 8 * ‖(L : ℂ) * (s + 1)‖ := this
      _ = 8 * (L * ‖s + 1‖) := by rw [norm_mul, Complex.norm_of_nonneg hL0]
      _ ≤ 8 * (δ * ‖s + 1‖) := by gcongr
      _ = 8 * δ * ‖s + 1‖ := by ring
  have hNb : ‖N‖ ≤ 9 := by
    rw [hN, hcp]
    calc _ ≤ ‖Complex.exp ((L : ℂ) * (s + 1))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 8 + 1 := by
          rw [Complex.norm_exp, hre, norm_one]; linarith
      _ = 9 := by norm_num
  have hNi := vk_interp (norm_nonneg N) hNb hNa hθ0 hθ1
  -- assemble
  have hden : ‖(δ : ℂ) * s * (s + 1)‖ = δ * ‖s‖ * ‖s + 1‖ := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hδ.le]
  unfold vkPhi
  rw [norm_div, hden]
  rw [div_le_iff₀ (by positivity)]
  have e1 : (8 * δ * ‖s + 1‖) ^ (1 - θ) = 8 ^ (1 - θ) * δ ^ (1 - θ) * ‖s + 1‖ ^ (1 - θ) := by
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by norm_num) hδ.le]
  have h9 : (9 : ℝ) ^ θ ≤ 9 := by
    calc (9:ℝ) ^ θ ≤ 9 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
      _ = 9 := Real.rpow_one 9
  have h8 : (8 : ℝ) ^ (1 - θ) ≤ 8 := by
    calc (8:ℝ) ^ (1 - θ) ≤ 8 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := Real.rpow_one 8
  -- δ^{1-θ} = δ · δ^{-θ};  ‖s+1‖^{1-θ} = ‖s+1‖ · ‖s+1‖^{-θ}
  have eδ : δ ^ (1 - θ) = δ * δ ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hδ, Real.rpow_one]
  have es : ‖s + 1‖ ^ (1 - θ) = ‖s + 1‖ * ‖s + 1‖ ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hs1n, Real.rpow_one]
  -- ‖s+1‖^{-θ} ≤ 2 u^{-θ}
  have hsθ : ‖s + 1‖ ^ (-θ) ≤ 2 * u ^ (-θ) := by
    have : ‖s + 1‖ ^ (-θ) ≤ (u / 2) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hs1 (by linarith)
    rw [Real.div_rpow hu0.le (by norm_num)] at this
    have h2θ : (2 : ℝ) ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h2θ' : 0 < (2 : ℝ) ^ (-θ) := by positivity
    calc ‖s + 1‖ ^ (-θ) ≤ u ^ (-θ) / 2 ^ (-θ) := this
      _ = u ^ (-θ) * (1 / 2 ^ (-θ)) := by ring
      _ ≤ u ^ (-θ) * 2 := by
          gcongr
          rw [div_le_iff₀ h2θ']
          have : (2 : ℝ) ^ (-(1 : ℝ)) ≤ 2 ^ (-θ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          rw [Real.rpow_neg_one] at this
          linarith
      _ = 2 * u ^ (-θ) := by ring
  have hupow : u ^ (-(1 + θ)) = u⁻¹ * u ^ (-θ) := by
    rw [neg_add, Real.rpow_add hu0, Real.rpow_neg_one]
  have hδp : 0 < δ ^ (-θ) := Real.rpow_pos_of_pos hδ _
  have hup : 0 < u ^ (-θ) := Real.rpow_pos_of_pos hu0 _
  have hsp : 0 ≤ ‖s + 1‖ ^ (-θ) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖N‖ ≤ 9 ^ θ * (8 * δ * ‖s + 1‖) ^ (1 - θ) := hNi
    _ = 9 ^ θ * 8 ^ (1 - θ) * δ * δ ^ (-θ) * ‖s + 1‖ * ‖s + 1‖ ^ (-θ) := by rw [e1, eδ, es]; ring
    _ ≤ 9 * 8 * δ * δ ^ (-θ) * ‖s + 1‖ * (2 * u ^ (-θ)) := by
        gcongr
    _ = 576 * δ ^ (-θ) * (u⁻¹ * u ^ (-θ)) * (δ * (u / 4) * ‖s + 1‖) := by
        field_simp; ring
    _ ≤ 576 * δ ^ (-θ) * (u⁻¹ * u ^ (-θ)) * (δ * ‖s‖ * ‖s + 1‖) := by
        gcongr
    _ = 576 * δ ^ (-θ) * u ^ (-(1 + θ)) * (δ * ‖s‖ * ‖s + 1‖) := by rw [hupow]

/-- `Z(s) = (s - 1) ζ(s)`, with its limit `1` at `s = 1`: an entire function. -/
noncomputable def vkZ : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem vkZ_eq {s : ℂ} (hs : s ≠ 1) : vkZ s = (s - 1) * riemannZeta s := by
  unfold vkZ; rw [Function.update_of_ne hs]

theorem vkZ_one : vkZ 1 = 1 := by unfold vkZ; simp

theorem vkZ_eventuallyEq {s : ℂ} (hs : s ≠ 1) : vkZ =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz using vkZ_eq hz

theorem vkZ_differentiable : Differentiable ℂ vkZ := by
  have hoff : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ vkZ s := fun s hs =>
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
      (vkZ_eventuallyEq hs)
  intro s
  by_cases hs : s = 1
  · subst hs
    have : AnalyticAt ℂ vkZ 1 := by
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      · filter_upwards [self_mem_nhdsWithin] with z hz using hoff z hz
      · unfold vkZ; rw [continuousAt_update_same]; exact riemannZeta_residue_one
    exact this.differentiableAt
  · exact hoff s hs

theorem vkZ_ne_zero (hnz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) {s : ℂ} (hs : 1 / 2 < s.re) :
    vkZ s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, vkZ_one]; exact one_ne_zero
  · rw [vkZ_eq h1]; exact mul_ne_zero (sub_ne_zero.mpr h1) (hnz s hs)

/-- `A(s) = -Z'(s)/Z(s) = -ζ'(s)/ζ(s) - 1/(s-1)`: the pole of `-ζ'/ζ` at `1` removed. -/
noncomputable def vkA (s : ℂ) : ℂ := -deriv vkZ s / vkZ s

theorem vkA_differentiableOn (hnz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) :
    DifferentiableOn ℂ vkA {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hd : DifferentiableAt ℂ (deriv vkZ) s :=
    ((vkZ_differentiable.analyticAt s).deriv).differentiableAt
  exact (hd.neg.div (vkZ_differentiable s) (vkZ_ne_zero hnz hs)).differentiableWithinAt

theorem vkA_eq {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    vkA s = -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) := by
  have hder : deriv vkZ s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [(vkZ_eventuallyEq hs1).deriv_eq]
    have h : HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    rw [h.deriv]; ring
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  unfold vkA
  rw [hder, vkZ_eq hs1]
  field_simp
  ring

/-- **Bound for `A` on the strip** from a bound for `ζ'/ζ`. -/
theorem vkA_bound (hnz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hld : ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * |s.im| ^ ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 → ‖vkA s‖ ≤ K * (1 + |s.im|) ^ ε := by
  obtain ⟨C, hC⟩ := hld
  have hcomp : IsCompact (Icc (1 / 2 + ε) 2 ×ℂ Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hsub : Icc (1 / 2 + ε) 2 ×ℂ Icc (-2 : ℝ) 2 ⊆ {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    rw [mem_reProdIm] at hs
    show 1 / 2 < s.re
    linarith [hs.1.1]
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn ((vkA_differentiableOn hnz).continuousOn.mono hsub)
  refine ⟨max C 0 + max M 0 + 1, by positivity, ?_⟩
  intro s h1 h2
  have hu : 1 ≤ (1 + |s.im|) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg s.im]) hε.le
  by_cases ht : 2 ≤ |s.im|
  · have hs1 : s ≠ 1 := by
      intro h; rw [h] at ht; simp at ht; norm_num at ht
    have hre : 1 / 2 < s.re := by linarith
    rw [vkA_eq hs1 (hnz s hre)]
    have hb1 : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ max C 0 * (1 + |s.im|) ^ ε := by
      rw [neg_div, norm_neg]
      calc _ ≤ C * |s.im| ^ ε := hC s h1 h2 ht
        _ ≤ max C 0 * |s.im| ^ ε := by gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (1 + |s.im|) ^ ε := by
            gcongr; linarith
    have hb2 : ‖1 / (s - 1)‖ ≤ 1 := by
      have : 1 ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        simp at this; linarith
      rw [norm_div, norm_one]
      exact div_le_one_of_le₀ this (norm_nonneg _)
    calc ‖-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)‖
        ≤ ‖-deriv riemannZeta s / riemannZeta s‖ + ‖1 / (s - 1)‖ := norm_sub_le _ _
      _ ≤ max C 0 * (1 + |s.im|) ^ ε + 1 * (1 + |s.im|) ^ ε := by nlinarith
      _ ≤ (max C 0 + max M 0 + 1) * (1 + |s.im|) ^ ε := by
          have := le_max_right M 0
          nlinarith
  · push Not at ht
    have hmem : s ∈ Icc (1 / 2 + ε) 2 ×ℂ Icc (-2 : ℝ) 2 := by
      rw [mem_reProdIm]
      exact ⟨⟨h1, h2⟩, ⟨by linarith [neg_abs_le s.im], by linarith [le_abs_self s.im]⟩⟩
    calc ‖vkA s‖ ≤ M := hM s hmem
      _ ≤ max M 0 * 1 := by simp
      _ ≤ (max C 0 + max M 0 + 1) * (1 + |s.im|) ^ ε := by
          have := le_max_right C 0
          have := le_max_right M 0
          nlinarith

/-! ### The smoothed explicit identity on `Re s = 2` -/

theorem vkPhi_differentiableAt {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (vkPhi δ) s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hb : ((1 + δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (1 + δ : ℝ) ≠ 0 by linarith)
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  unfold vkPhi
  refine ((((differentiableAt_id.add_const 1).const_cpow (Or.inl hb)).sub_const 1)).div ?_ ?_
  · fun_prop
  · exact mul_ne_zero (mul_ne_zero hδ0 hs0) hs1

theorem vkLine_continuous (σ : ℝ) : Continuous (vkLine σ) := by unfold vkLine; fun_prop

theorem vkPhi_line_continuous {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    Continuous (fun t : ℝ => vkPhi δ (vkLine σ t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact ((vkPhi_differentiableAt hδ (by rw [vkLine_re]; exact hσ)).continuousAt).comp
    (vkLine_continuous σ).continuousAt

theorem vk_dom_integrable {r : ℝ} (hr : 1 < r) (K : ℝ) :
    Integrable (fun t : ℝ => K * (1 + |t|) ^ (-r)) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using this.const_mul K

theorem vkPhi_line_bound {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 2) (t : ℝ) :
    ‖vkPhi δ (vkLine σ t)‖ ≤ 576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)) := by
  have := vkPhi_norm_le hδ hδ1 zero_le_one le_rfl (s := vkLine σ t) (by rw [vkLine_re]; exact h1)
    (by rw [vkLine_re]; exact h2)
  rw [vkLine_im] at this
  convert this using 3; norm_num

theorem vkPhi_line_integrable {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 2) :
    Integrable (fun t : ℝ => vkPhi δ (vkLine σ t)) :=
  (vk_dom_integrable (r := 2) (by norm_num) _).mono' (vkPhi_line_continuous hδ (by linarith)).aestronglyMeasurable
    (Eventually.of_forall fun t => vkPhi_line_bound hδ hδ1 h1 h2 t)

theorem vk_W_mellinConvergent {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t => ((vkW δ t : ℝ) : ℂ)) s := by
  have h1 := vk_ramp_integrableOn (a := 1 + δ) (by linarith) hs
  have h2 := vk_ramp_integrableOn (a := 1) one_pos hs
  have hfun : (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((vkW δ t : ℝ) : ℂ)) =
      fun t : ℝ => (1 / (δ : ℂ)) * ((t : ℂ) ^ (s - 1) • ((vkRamp (1 + δ) t : ℝ) : ℂ) -
        (t : ℂ) ^ (s - 1) • ((vkRamp 1 t : ℝ) : ℂ)) := by
    have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    funext t; unfold vkW; simp only [smul_eq_mul]; push_cast; field_simp
  unfold MellinConvergent
  rw [hfun]
  exact (h1.sub h2).const_mul _

/-- **Mellin inversion for the weight**, on the line `Re s = 2`. -/
theorem vkW_inversion {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {y : ℝ} (hy : 0 < y) :
    ((vkW δ y : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℝ) •
      ∫ t : ℝ, (y : ℂ) ^ (-vkLine 2 t) * vkPhi δ (vkLine 2 t) := by
  have hm : ∀ t : ℝ, mellin (fun t => ((vkW δ t : ℝ) : ℂ)) (vkLine 2 t) = vkPhi δ (vkLine 2 t) :=
    fun t => vk_mellin_W hδ (by rw [vkLine_re]; norm_num)
  have hVI : VerticalIntegrable (mellin (fun t => ((vkW δ t : ℝ) : ℂ))) 2 := by
    unfold VerticalIntegrable
    have : (fun y : ℝ => mellin (fun t => ((vkW δ t : ℝ) : ℂ)) ((2 : ℝ) + y * I)) =
        fun y => vkPhi δ (vkLine 2 y) := by
      funext y; rw [← hm y]; rfl
    rw [this]
    exact vkPhi_line_integrable hδ hδ1 (by norm_num) le_rfl
  have h := mellinInv_mellin_eq 2 (fun t => ((vkW δ t : ℝ) : ℂ)) hy
    (vk_W_mellinConvergent hδ (by norm_num)) hVI
    (Complex.continuous_ofReal.comp (vkW_continuous δ)).continuousAt
  rw [← h]
  unfold mellinInv
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  simp only [smul_eq_mul]
  rw [show ((2 : ℝ) : ℂ) + (t : ℂ) * I = vkLine 2 t from rfl, hm t]

/-- `(a/b)^{-s} = a^{-s} b^{s}` for `a, b > 0`. -/
theorem vk_cpow_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    (((a / b : ℝ)) : ℂ) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ s := by
  have hab : 0 < a / b := div_pos ha hb
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hab.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hb.ne'), ← Complex.exp_add,
    ← Complex.ofReal_log hab.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
    Real.log_div ha.ne' hb.ne']
  congr 1; push_cast; ring

/-- `vkLine 2 t` has real part `2`. -/
theorem vkLine_two_re (t : ℝ) : (vkLine 2 t).re = 2 := vkLine_re 2 t

noncomputable abbrev vkLam : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-- The `n`-th term of the sum side, as an integral over the line. -/
noncomputable def vkF (δ x : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term vkLam (vkLine 2 t) n * ((x : ℂ) ^ vkLine 2 t * vkPhi δ (vkLine 2 t))

theorem vk_norm_term_line (n : ℕ) (t : ℝ) :
    ‖LSeries.term vkLam (vkLine 2 t) n‖ = ‖LSeries.term vkLam (2 : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, vkLine_two_re]; simp

theorem vk_cpow_line_norm {x : ℝ} (hx : 0 < x) (σ t : ℝ) : ‖(x : ℂ) ^ vkLine σ t‖ = x ^ σ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, vkLine_re]

theorem vkF_bound {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (n : ℕ) (t : ℝ) :
    ‖vkF δ x n t‖ ≤ ‖LSeries.term vkLam (2 : ℂ) n‖ * (x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) *
      (1 + |t|) ^ (-(2 : ℝ)))) := by
  unfold vkF
  rw [norm_mul, norm_mul, vk_norm_term_line, vk_cpow_line_norm hx]
  gcongr
  exact vkPhi_line_bound hδ hδ1 (by norm_num) le_rfl t

theorem vkF_continuous {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (n : ℕ) : Continuous (vkF δ x n) := by
  unfold vkF
  refine Continuous.mul ?_ ((Continuous.const_cpow (vkLine_continuous 2) (Or.inl (by exact_mod_cast hx.ne'))).mul
    (vkPhi_line_continuous hδ (by norm_num)))
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]; exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div (Continuous.const_cpow (vkLine_continuous 2)
      (Or.inl (by exact_mod_cast hn))) (fun t => by
        apply Complex.cpow_ne_zero_iff_of_exponent_ne_zero _ |>.mpr
        · exact_mod_cast hn
        · intro h; have := congrArg Complex.re h; rw [vkLine_re] at this; simp at this)

theorem vkF_integrable {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (n : ℕ) :
    Integrable (vkF δ x n) :=
  ((vk_dom_integrable (r := 2) (by norm_num) (576 * δ ^ (-(1 : ℝ)))).const_mul
      (‖LSeries.term vkLam (2 : ℂ) n‖ * x ^ (2 : ℝ))).mono'
    (vkF_continuous hδ hx n).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      have := vkF_bound hδ hδ1 hx n t
      calc _ ≤ _ := this
        _ = _ := by ring)

theorem vk_term_summable_norm : Summable (fun n => ‖LSeries.term vkLam (2 : ℂ) n‖) :=
  summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))

/-- One term: `Λ(n) φ(n/x) = (1/2π) ∫ F_n`. -/
theorem vk_term_eq {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (n : ℕ) :
    vkLam n * ((vkW δ (n / x) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, vkF δ x n t := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [vkF, LSeries.term_zero, vkLam]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpt : ∀ t : ℝ, vkLam n * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-vkLine 2 t) * vkPhi δ (vkLine 2 t))
        = vkF δ x n t := by
      intro t
      rw [vk_cpow_div hn0 hx, Complex.cpow_neg]
      unfold vkF
      rw [LSeries.term_of_ne_zero hn]
      push_cast
      ring
    rw [vkW_inversion hδ hδ1 (div_pos hn0 hx), mul_smul_comm, ← integral_const_mul]
    exact congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) (integral_congr_ae (Eventually.of_forall hpt))

/-- The kernel on a vertical line: `K(s) = x^s Φ_δ(s)`. -/
noncomputable def vkK (δ x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s * vkPhi δ s

theorem vkK_line_continuous {δ x σ : ℝ} (hδ : 0 < δ) (hx : 0 < x) (hσ : 0 < σ) :
    Continuous (fun t : ℝ => vkK δ x (vkLine σ t)) :=
  (Continuous.const_cpow (vkLine_continuous σ) (Or.inl (by exact_mod_cast hx.ne'))).mul
    (vkPhi_line_continuous hδ hσ)

theorem vkLine_two_sub_one_ne (t : ℝ) : vkLine 2 t - 1 ≠ 0 := by
  intro h; have := congrArg Complex.re h; rw [sub_re, vkLine_re] at this; norm_num at this

theorem vk_inv_line_continuous' : Continuous (fun t : ℝ => (vkLine 2 t - 1)⁻¹) := by
  have h1 : Continuous (fun t : ℝ => vkLine 2 t - 1) := (vkLine_continuous 2).sub continuous_const
  exact h1.inv₀ (fun t => vkLine_two_sub_one_ne t)

theorem vk_inv_line_continuous : Continuous (fun t : ℝ => 1 / (vkLine 2 t - 1)) := by
  simp only [one_div]; exact vk_inv_line_continuous'

theorem vk_sum_eq {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) :
    ∑' n : ℕ, vkLam n * ((vkW δ (n / x) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℝ) •
      ∫ t : ℝ, LSeries vkLam (vkLine 2 t) * vkK δ x (vkLine 2 t) := by
  set D : ℝ := ∫ t : ℝ, x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ))) with hD
  have hgi : Integrable (fun t : ℝ => x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)))) := by
    have := (vk_dom_integrable (r := 2) (by norm_num) (576 * δ ^ (-(1 : ℝ)))).const_mul (x ^ (2 : ℝ))
    exact this
  have hsum : Summable (fun n => ∫ t : ℝ, ‖vkF δ x n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
      (vk_term_summable_norm.mul_right D)
    calc ∫ t : ℝ, ‖vkF δ x n t‖ ≤ ∫ t : ℝ, ‖LSeries.term vkLam (2 : ℂ) n‖ *
          (x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)))) :=
          integral_mono (vkF_integrable hδ hδ1 hx n).norm (hgi.const_mul _) (fun t => vkF_bound hδ hδ1 hx n t)
      _ = ‖LSeries.term vkLam (2 : ℂ) n‖ * D := by rw [integral_const_mul]
  have hH := hasSum_integral_of_summable_integral_norm (fun n => vkF_integrable hδ hδ1 hx n) hsum
  have hterm : (fun n : ℕ => vkLam n * ((vkW δ (n / x) : ℝ) : ℂ)) =
      fun n => (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, vkF δ x n t := funext (vk_term_eq hδ hδ1 hx)
  rw [hterm, (hH.const_smul ((1 / (2 * Real.pi) : ℝ))).tsum_eq]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  show ∑' n : ℕ, vkF δ x n t = LSeries vkLam (vkLine 2 t) * vkK δ x (vkLine 2 t)
  unfold vkF vkK
  rw [tsum_mul_right]
  rfl

/-- `∫_{u>1} u^{-s} du = 1/(s-1)` on `Re s = 2`. -/
theorem vk_integral_Ioi_cpow (t : ℝ) :
    ∫ u : ℝ in Ioi 1, (u : ℂ) ^ (-vkLine 2 t) = 1 / (vkLine 2 t - 1) := by
  have hre : (-vkLine 2 t).re < -1 := by rw [neg_re, vkLine_re]; norm_num
  rw [integral_Ioi_cpow_of_lt hre one_pos]
  have hne : vkLine 2 t - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [sub_re, vkLine_re] at this; norm_num at this
  have hne' : -vkLine 2 t + 1 ≠ 0 := by
    intro h; apply hne; linear_combination -h
  rw [Complex.ofReal_one, one_cpow]
  field_simp
  ring

theorem vk_int_eq {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) :
    ∫ u : ℝ in Ioi 1, ((vkW δ (u / x) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℝ) •
      ∫ t : ℝ, vkK δ x (vkLine 2 t) * (1 / (vkLine 2 t - 1)) := by
  set G : ℝ → ℝ → ℂ := fun u t => (u : ℂ) ^ (-vkLine 2 t) * vkK δ x (vkLine 2 t) with hG
  have step1 : ∀ u ∈ Ioi (1 : ℝ), ((vkW δ (u / x) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, G u t := by
    intro u hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    rw [vkW_inversion hδ hδ1 (div_pos hu0 hx)]
    refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) (integral_congr_ae (Eventually.of_forall fun t => ?_))
    simp only [hG]
    rw [vk_cpow_div hu0 hx]; unfold vkK; ring
  rw [setIntegral_congr_fun measurableSet_Ioi step1, integral_smul]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) ?_
  -- Fubini
  have hdom : Integrable (fun p : ℝ × ℝ => p.1 ^ (-(2 : ℝ)) *
      (x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |p.2|) ^ (-(2 : ℝ)))))
      ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
    have h1 : Integrable (fun u : ℝ => u ^ (-(2 : ℝ))) (volume.restrict (Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    have h2 : Integrable (fun t : ℝ => x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)))) :=
      (vk_dom_integrable (r := 2) (by norm_num) (576 * δ ^ (-(1 : ℝ)))).const_mul (x ^ (2 : ℝ))
    exact h1.mul_prod h2
  have hmeas : AEStronglyMeasurable (Function.uncurry G) ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
    have hK : Continuous (fun t : ℝ => vkK δ x (vkLine 2 t)) := vkK_line_continuous hδ hx (by norm_num)
    have hm : Measurable (Function.uncurry G) := by
      have a1 : Measurable (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) := Complex.measurable_ofReal.comp measurable_fst
      have a2 : Measurable (fun p : ℝ × ℝ => -vkLine 2 p.2) :=
        ((vkLine_continuous 2).neg.measurable).comp measurable_snd
      have a3 : Measurable (fun p : ℝ × ℝ => vkK δ x (vkLine 2 p.2)) := hK.measurable.comp measurable_snd
      exact (a1.pow a2).mul a3
    exact hm.aestronglyMeasurable
  have hint : Integrable (Function.uncurry G) ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
    refine hdom.mono' hmeas ?_
    have hpr : (volume.restrict (Ioi (1 : ℝ))).prod (volume : Measure ℝ) =
        ((volume : Measure ℝ).prod volume).restrict (Ioi (1 : ℝ) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hpr, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
    refine Eventually.of_forall fun p hp => ?_
    have hp1 : (1 : ℝ) < p.1 := hp.1
    have hp0 : (0 : ℝ) < p.1 := lt_trans one_pos hp1
    change ‖(p.1 : ℂ) ^ (-vkLine 2 p.2) * vkK δ x (vkLine 2 p.2)‖ ≤ _
    unfold vkK
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp0, neg_re, vkLine_re,
      vk_cpow_line_norm hx]
    gcongr
    exact vkPhi_line_bound hδ hδ1 (by norm_num) le_rfl p.2
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [hG]
  rw [integral_mul_const, vk_integral_Ioi_cpow]
  ring

theorem vk_logDeriv_eq_A_line (hnz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) (t : ℝ) :
    LSeries vkLam (vkLine 2 t) = vkA (vkLine 2 t) + 1 / (vkLine 2 t - 1) := by
  have hre : 1 < (vkLine 2 t).re := by rw [vkLine_re]; norm_num
  have hne : vkLine 2 t ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [vkLine_re] at this; norm_num at this
  rw [vkA_eq hne (hnz _ (by linarith)), ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
  ring

/-- **The identity on `Re s = 2`**: `Σ Λ(n) φ(n/x) − ∫_{u>1} φ(u/x) du = (1/2π) ∫ x^s Φ(s) A(s)`. -/
theorem vk_diff_eq (hnz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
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
    rw [vk_logDeriv_eq_A_line hnz t]; ring
  · refine (hKA.add hK1).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    rw [vk_logDeriv_eq_A_line hnz t]; ring

/-! ### The shift to `Re s = 1/2 + ε` and the bound -/

theorem vk_strip_bound (hnz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) {ε KA : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (hKA0 : 0 ≤ KA)
    (hKA : ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 → ‖vkA s‖ ≤ KA * (1 + |s.im|) ^ ε)
    {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 1 ≤ x) (s : ℂ) (h1 : 1 / 2 + ε ≤ s.re) (h2 : s.re ≤ 2) :
    ‖vkK δ x s * vkA s‖ ≤ (x ^ s.re * 576 * δ ^ (-(2 * ε)) * KA) * (1 + |s.im|) ^ (-(1 + ε)) := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < 1 + |s.im| := by positivity
  have hP := vkPhi_norm_le hδ hδ1 (θ := 2 * ε) (by linarith) (by linarith) (s := s) (by linarith) h2
  unfold vkK
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hA := hKA s h1 h2
  have hcomb : (1 + |s.im|) ^ (-(1 + 2 * ε)) * (1 + |s.im|) ^ ε = (1 + |s.im|) ^ (-(1 + ε)) := by
    rw [← Real.rpow_add hu]; ring_nf
  calc x ^ s.re * ‖vkPhi δ s‖ * ‖vkA s‖
      ≤ x ^ s.re * (576 * δ ^ (-(2 * ε)) * (1 + |s.im|) ^ (-(1 + 2 * ε))) * (KA * (1 + |s.im|) ^ ε) := by
        gcongr
    _ = (x ^ s.re * 576 * δ ^ (-(2 * ε)) * KA) * ((1 + |s.im|) ^ (-(1 + 2 * ε)) * (1 + |s.im|) ^ ε) := by ring
    _ = _ := by rw [hcomb]

/-- **The smoothed bound.** Under the hypotheses, `|Σ Λ(n) φ_δ(n/x) − ∫_{u>1} φ_δ(u/x) du| ≤ B x^{1/2+ε} δ^{−2ε}`. -/
theorem vk_smoothed_bound (hnz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4)
    (hld : ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * |s.im| ^ ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x δ : ℝ, 1 ≤ x → 0 < δ → δ ≤ 1 →
      |(∑' n : ℕ, ArithmeticFunction.vonMangoldt n * vkW δ (n / x)) - ∫ u : ℝ in Ioi 1, vkW δ (u / x)|
        ≤ B * x ^ ((1 : ℝ) / 2 + ε) * δ ^ (-(2 * ε)) := by
  obtain ⟨KA, hKA0, hKA⟩ := vkA_bound hnz hε hld
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + ε)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun t => by positivity
  refine ⟨1 / (2 * Real.pi) * (576 * KA * J), by positivity, ?_⟩
  intro x δ hx hδ hδ1
  have hx0 : 0 < x := by linarith
  set σ0 : ℝ := 1 / 2 + ε with hσ0
  set f : ℂ → ℂ := fun s => vkK δ x s * vkA s with hf
  have hfa : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ f s := by
    intro s hre
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hx0.ne'))
    have h2 := vkPhi_differentiableAt hδ (s := s) (by linarith)
    have h3 : DifferentiableAt ℂ vkA s :=
      (vkA_differentiableOn hnz).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
    exact (h1.mul h2).mul h3
  have hfd : DifferentiableOn ℂ f {s : ℂ | σ0 ≤ s.re ∧ s.re ≤ 2} := fun s hs =>
    (hfa s (by linarith [hs.1])).differentiableWithinAt
  have hbd : ∀ s : ℂ, σ0 ≤ s.re → s.re ≤ 2 →
      ‖f s‖ ≤ (x ^ (2 : ℝ) * 576 * δ ^ (-(2 * ε)) * KA) * (1 + |s.im|) ^ (-(1 + ε)) := by
    intro s h1 h2
    refine (vk_strip_bound hnz hε hε4 hKA0 hKA hδ hδ1 hx s h1 h2).trans ?_
    gcongr
  have hshift := vk_shift f (a := σ0) (b := 2) (by linarith) (by linarith : (1 : ℝ) < 1 + ε) hfd hbd
  -- integrability on the line Re s = 2
  have hcont2 : Continuous (fun t : ℝ => f (vkLine 2 t)) := by
    rw [continuous_iff_continuousAt]; intro t
    exact ((hfa _ (by rw [vkLine_re]; norm_num)).continuousAt).comp (vkLine_continuous 2).continuousAt
  have hKAint : Integrable (fun t : ℝ => vkK δ x (vkLine 2 t) * vkA (vkLine 2 t)) := by
    refine (vk_dom_integrable (r := 1 + ε) (by linarith) (x ^ (2 : ℝ) * 576 * δ ^ (-(2 * ε)) * KA)).mono'
      hcont2.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have := hbd (vkLine 2 t) (by rw [vkLine_re]; linarith) (by rw [vkLine_re])
    rwa [vkLine_im] at this
  have hid := vk_diff_eq hnz hδ hδ1 hx0 hKAint
  -- the line Re s = σ0
  have hline : ∀ t : ℝ, ‖f (vkLine σ0 t)‖ ≤ (x ^ σ0 * 576 * δ ^ (-(2 * ε)) * KA) * (1 + |t|) ^ (-(1 + ε)) := by
    intro t
    have := vk_strip_bound hnz hε hε4 hKA0 hKA hδ hδ1 hx (vkLine σ0 t) (by rw [vkLine_re]) (by rw [vkLine_re]; linarith)
    rwa [vkLine_re, vkLine_im] at this
  have hnorm : ‖∫ t : ℝ, f (vkLine σ0 t)‖ ≤ (x ^ σ0 * 576 * δ ^ (-(2 * ε)) * KA) * J := by
    calc ‖∫ t : ℝ, f (vkLine σ0 t)‖ ≤ ∫ t : ℝ, (x ^ σ0 * 576 * δ ^ (-(2 * ε)) * KA) * (1 + |t|) ^ (-(1 + ε)) :=
          norm_integral_le_of_norm_le (vk_dom_integrable (r := 1 + ε) (by linarith) _)
            (Eventually.of_forall hline)
      _ = _ := by rw [integral_const_mul]
  -- back to real numbers
  have hS : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * vkW δ (n / x) : ℝ) : ℂ) =
      ∑' n : ℕ, vkLam n * ((vkW δ (n / x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; push_cast; rfl
  have hI : ((∫ u : ℝ in Ioi 1, vkW δ (u / x) : ℝ) : ℂ) = ∫ u : ℝ in Ioi 1, ((vkW δ (u / x) : ℝ) : ℂ) :=
    integral_ofReal.symm
  have hc : ‖((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * vkW δ (n / x) -
      ∫ u : ℝ in Ioi 1, vkW δ (u / x) : ℝ) : ℂ)‖ =
      |(∑' n : ℕ, ArithmeticFunction.vonMangoldt n * vkW δ (n / x)) - ∫ u : ℝ in Ioi 1, vkW δ (u / x)| :=
    Complex.norm_real _
  rw [← hc, Complex.ofReal_sub, hS, hI, hid]
  have h2pi : 0 < 1 / (2 * Real.pi) := by positivity
  rw [norm_smul, Real.norm_of_nonneg h2pi.le]
  have heq : (∫ t : ℝ, vkK δ x (vkLine 2 t) * vkA (vkLine 2 t)) = ∫ t : ℝ, f (vkLine σ0 t) := by
    rw [hshift]
  rw [heq]
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, f (vkLine σ0 t)‖
      ≤ 1 / (2 * Real.pi) * ((x ^ σ0 * 576 * δ ^ (-(2 * ε)) * KA) * J) := by gcongr
    _ = _ := by ring

/-! ### Removing the smoothing -/

theorem vk_W_div_eq_zero {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) {u : ℝ} (hu : (1 + δ) * x ≤ u) :
    vkW δ (u / x) = 0 :=
  vkW_eq_zero hδ (by rw [le_div_iff₀ hx]; linarith)

theorem vk_W_div_eq_one {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) {u : ℝ} (hu : u ≤ x) :
    vkW δ (u / x) = 1 :=
  vkW_eq_one hδ (by rw [div_le_one hx]; exact hu)

theorem vk_S_summable {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    Summable (fun k : ℕ => ArithmeticFunction.vonMangoldt k * vkW δ (k / x)) := by
  apply summable_of_ne_finset_zero (s := Finset.range ⌈(1 + δ) * x⌉₊)
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  have : (1 + δ) * x ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  rw [vk_W_div_eq_zero hδ hx this, mul_zero]

theorem vk_psi_le_S {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤
      ∑' k : ℕ, ArithmeticFunction.vonMangoldt k * vkW δ (k / (n : ℝ)) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k
      = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k * vkW δ (k / (n : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [vk_W_div_eq_one hδ hN (by exact_mod_cast (Finset.mem_Icc.mp hk).2), mul_one]
    _ ≤ _ := (vk_S_summable hδ hN).sum_le_tsum _
        (fun k _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (vkW_nonneg hδ _))

theorem vk_S_le_psi {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, ArithmeticFunction.vonMangoldt k * vkW δ (k / ((n : ℝ) / (1 + δ))) ≤
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < n / (1 + δ) := div_pos hN (by linarith)
  rw [tsum_eq_sum (s := Finset.Icc 1 n)]
  · refine Finset.sum_le_sum fun k _ => ?_
    calc ArithmeticFunction.vonMangoldt k * vkW δ (k / ((n : ℝ) / (1 + δ)))
        ≤ ArithmeticFunction.vonMangoldt k * 1 :=
          mul_le_mul_of_nonneg_left (vkW_le_one hδ _) ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := mul_one _
  · intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp
    · have hkn : n + 1 ≤ k := by
        by_contra h
        exact hk (Finset.mem_Icc.mpr ⟨hpos, by omega⟩)
      have : (1 + δ) * ((n : ℝ) / (1 + δ)) ≤ k := by
        rw [mul_div_cancel₀ _ (by linarith)]
        have : ((n + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hkn
        push_cast at this; linarith
      rw [vk_W_div_eq_zero hδ hx this, mul_zero]

theorem vk_I_integrableOn {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    IntegrableOn (fun u : ℝ => vkW δ (u / x)) (Ioi 1) := by
  have hx0 : 0 < x := by linarith
  have hle : (1 : ℝ) ≤ (1 + δ) * x := by nlinarith
  rw [← Ioc_union_Ioi_eq_Ioi hle]
  refine IntegrableOn.union ?_ ?_
  · exact ((vkW_continuous δ).comp (continuous_id.div_const x)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · refine integrableOn_zero.congr_fun (fun u hu => ?_) measurableSet_Ioi
    exact (vk_W_div_eq_zero hδ hx0 (le_of_lt (mem_Ioi.mp hu))).symm

theorem vk_I_ge {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    x - 1 ≤ ∫ u : ℝ in Ioi 1, vkW δ (u / x) := by
  have hx0 : 0 < x := by linarith
  calc x - 1 = ∫ u : ℝ in Ioc 1 x, (1 : ℝ) := by simp [hx]
    _ = ∫ u : ℝ in Ioc 1 x, vkW δ (u / x) :=
        setIntegral_congr_fun measurableSet_Ioc (fun u hu => (vk_W_div_eq_one hδ hx0 hu.2).symm)
    _ ≤ ∫ u : ℝ in Ioi 1, vkW δ (u / x) :=
        setIntegral_mono_set (vk_I_integrableOn hδ hx)
          (Eventually.of_forall fun u => vkW_nonneg hδ _) (Eventually.of_forall fun u (hu : u ∈ Ioc (1 : ℝ) x) => (Ioc_subset_Ioi_self hu : u ∈ Ioi (1 : ℝ)))

theorem vk_I_le {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    ∫ u : ℝ in Ioi 1, vkW δ (u / x) ≤ (1 + δ) * x - 1 := by
  have hx0 : 0 < x := by linarith
  have hle : (1 : ℝ) ≤ (1 + δ) * x := by nlinarith
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    (s := Ioc 1 ((1 + δ) * x))]
  · calc ∫ u : ℝ in Ioc 1 ((1 + δ) * x), vkW δ (u / x) ≤ ∫ u : ℝ in Ioc 1 ((1 + δ) * x), (1 : ℝ) :=
          setIntegral_mono_on ((vk_I_integrableOn hδ hx).mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by simp)) measurableSet_Ioc (fun u _ => vkW_le_one hδ _)
      _ = (1 + δ) * x - 1 := by simp [hle]
  · intro u hu
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hu
    exact vk_W_div_eq_zero hδ hx0 (le_of_lt (hu.2 hu.1))

/-- **RH-type input ⟹ `ψ(n) = n + O(n^{1/2+ε})`.** If `ζ` has no zero on `Re s > 1/2` and `ζ'/ζ(s) = O(|t|^ε)`
on `1/2 + ε ≤ σ ≤ 2`, `|t| ≥ 2`, for every `ε > 0`, then `|ψ(n) − n| ≤ C_ε n^{1/2+ε}`. -/
theorem vk_psi_bound (hnz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0)
    (hld : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * |s.im| ^ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k - (n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  set e : ℝ := min (ε / 2) (1 / 4) with he
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he4 : e ≤ 1 / 4 := min_le_right _ _
  have he2 : 2 * e ≤ ε := by have := min_le_left (ε / 2) (1 / 4); linarith
  obtain ⟨B, hB0, hB⟩ := vk_smoothed_bound hnz he0 he4 (hld e he0)
  refine ⟨B + 2, fun n hn => ?_⟩
  set N : ℝ := (n : ℝ) with hNdef
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by linarith
  set ψ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k with hψ
  have hP1 : 1 ≤ N ^ ((1 : ℝ) / 2 + ε) := Real.one_le_rpow hN1 (by linarith)
  rcases eq_or_lt_of_le hn with h1 | h2
  · -- n = 1
    subst h1
    have : ψ = 0 := by simp [hψ]
    rw [this]; simp only [hNdef, Nat.cast_one, zero_sub, abs_neg, abs_one, Real.one_rpow, mul_one]
    linarith
  · have h2' : 2 ≤ n := h2
    have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast h2'
    set δ : ℝ := N ^ (-(1 : ℝ) / 2) with hδdef
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos hN0 _
    have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    have hδN : δ * N = N ^ ((1 : ℝ) / 2) := by
      rw [hδdef, ← Real.rpow_add_one hN0.ne']; norm_num
    have hδe : δ ^ (-(2 * e)) = N ^ e := by
      rw [hδdef, ← Real.rpow_mul hN0.le]; ring_nf
    have hpow : N ^ ((1 : ℝ) / 2 + e) * N ^ e ≤ N ^ ((1 : ℝ) / 2 + ε) := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hhalf : N ^ ((1 : ℝ) / 2) ≤ N ^ ((1 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    -- upper bound
    have hup := hB N δ hN1 hδ0 hδ1
    have hS1 : ψ ≤ ∑' k : ℕ, ArithmeticFunction.vonMangoldt k * vkW δ (k / N) := vk_psi_le_S hδ0 hn
    have hI1 := vk_I_le hδ0 hN1
    have hupper : ψ - N ≤ N ^ ((1 : ℝ) / 2) + B * (N ^ ((1 : ℝ) / 2 + e) * N ^ e) := by
      have := (le_abs_self _).trans hup
      rw [hδe] at this
      nlinarith
    -- lower bound
    set x' : ℝ := N / (1 + δ) with hx'
    have hx'1 : 1 ≤ x' := by rw [hx', le_div_iff₀ (by linarith)]; linarith
    have hx'N : x' ≤ N := div_le_self hN0.le (by linarith)
    have hx'low : N - δ * N ≤ x' := by
      rw [hx', le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg hN0.le (sq_nonneg δ)]
    have hlo := hB x' δ hx'1 hδ0 hδ1
    have hS2 : ∑' k : ℕ, ArithmeticFunction.vonMangoldt k * vkW δ (k / x') ≤ ψ := vk_S_le_psi hδ0 hn
    have hI2 := vk_I_ge hδ0 hx'1
    have hx'pow : x' ^ ((1 : ℝ) / 2 + e) ≤ N ^ ((1 : ℝ) / 2 + e) :=
      Real.rpow_le_rpow (by linarith) hx'N (by linarith)
    have hlower : N - ψ ≤ N ^ ((1 : ℝ) / 2) + 1 + B * (N ^ ((1 : ℝ) / 2 + e) * N ^ e) := by
      rw [hδe] at hlo
      have hBx : B * x' ^ ((1 : ℝ) / 2 + e) * N ^ e ≤ B * (N ^ ((1 : ℝ) / 2 + e) * N ^ e) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx'pow (by positivity)) hB0
      have h3 := (abs_le.mp hlo).1
      linarith
    have hBB : B * (N ^ ((1 : ℝ) / 2 + e) * N ^ e) ≤ B * N ^ ((1 : ℝ) / 2 + ε) :=
      mul_le_mul_of_nonneg_left hpow hB0
    rw [abs_le]
    constructor <;> nlinarith

end AST.LEFM.RH
