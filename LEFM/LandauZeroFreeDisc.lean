import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# AST.LEFM — Landau's lemma, the zero-free disc (version 24)

The analytic tool behind `ShiftBound` and `ZeroBound`. If `f` is analytic on the closed disc `|z − s₀| ≤ r`, has no
zeros there, and `|f(z)| ≤ e^M |f(s₀)|`, then `|f'/f(s₀)| ≤ 2M/r` (`landau_zeroFree_disc_logDeriv_le`).

Proof, every step in Mathlib:
1. `f'/f` is holomorphic on the open disc, so it has a primitive `L` with `L(s₀) = 0` (Morera on a disc,
   `DifferentiableOn.isExactOn_ball`).
2. `f · e^{−L}` has derivative `0` on the disc, so it is the constant `f(s₀)`; hence `|f| = |f(s₀)| e^{Re L}` and
   `Re L ≤ M` (`landau_log_primitive`).
3. For `M' > M`, `w = L/(2M' − L)` maps the disc into the unit disc with `w(s₀) = 0` and `w'(s₀) = L'(s₀)/(2M')`; the
   Schwarz lemma (`Complex.norm_deriv_le_div_of_mapsTo_ball`) gives `|L'(s₀)| ≤ 2M'/r`, and `M' ↓ M` gives `2M/r`.
-/

namespace AST.LEFM.RH

/-- If `‖f s₀‖ ≠ 0` and `‖f z‖ ≤ exp M * ‖f s₀‖`, then `log ‖f z‖ ≤ M + log ‖f s₀‖`. -/
theorem log_norm_le_add_of_exp_bound {f : ℂ → ℂ} {s₀ z : ℂ} {M : ℝ}
    (hf₀ : ‖f s₀‖ ≠ 0) (hz : ‖f z‖ ≠ 0)
    (hb : ‖f z‖ ≤ Real.exp M * ‖f s₀‖) :
    Real.log ‖f z‖ ≤ M + Real.log ‖f s₀‖ := by
  have hpos₀ : 0 < ‖f s₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf₀)
  have hposz : 0 < ‖f z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  calc Real.log ‖f z‖
      ≤ Real.log (Real.exp M * ‖f s₀‖) := Real.log_le_log hposz hb
    _ = Real.log (Real.exp M) + Real.log ‖f s₀‖ :=
        Real.log_mul (Real.exp_pos M).ne' hpos₀.ne'
    _ = M + Real.log ‖f s₀‖ := by rw [Real.log_exp M]

/-- A norm bound `‖w‖ ≤ B` bounds the real part. -/
theorem re_le_of_norm_le {w : ℂ} {B : ℝ} (h : ‖w‖ ≤ B) : w.re ≤ B :=
  le_trans (Complex.re_le_norm w) h

/-- A bound on `‖f'/f(s₀)‖` bounds `Re(f'/f)(s₀)`. -/
theorem re_logDeriv_le_of_norm_bound {f : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ}
    (h : ‖deriv f s₀ / f s₀‖ ≤ 2 * M / r) :
    (deriv f s₀ / f s₀).re ≤ 2 * M / r :=
  re_le_of_norm_le h

/-- `‖z‖ ≤ ‖2M − z‖` when `Re z ≤ M` and `M ≥ 0`. -/
theorem norm_le_norm_two_mul_sub_of_re_le {M : ℝ} {z : ℂ} (hM : 0 ≤ M) (hz : z.re ≤ M) :
    ‖z‖ ≤ ‖((2 * M : ℝ) : ℂ) - z‖ := by
  have h1 : ‖z‖ ^ 2 ≤ ‖((2 * M : ℝ) : ℂ) - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  first
    | exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1
    | exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
    | nlinarith [norm_nonneg z, norm_nonneg (((2 * M : ℝ) : ℂ) - z)]

/-- **Step 1–2**: a primitive `L` of `f'/f` on the open disc with `L(s₀) = 0` and `Re L ≤ M`. -/
theorem landau_log_primitive (f : ℂ → ℂ) (s₀ : ℂ) (r M : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall s₀ r))
    (hzero : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ r, ‖f z‖ ≤ Real.exp M * ‖f s₀‖) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧ (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv f z / f z) z) ∧
      ∀ z ∈ Metric.ball s₀ r, (L z).re ≤ M := by
  have hsub : Metric.ball s₀ r ⊆ Metric.closedBall s₀ r := Metric.ball_subset_closedBall
  have hfd : DifferentiableOn ℂ f (Metric.ball s₀ r) := hf.differentiableOn.mono hsub
  have hf'd : DifferentiableOn ℂ (deriv f) (Metric.ball s₀ r) := hf.deriv.differentiableOn.mono hsub
  have hne : ∀ z ∈ Metric.ball s₀ r, f z ≠ 0 := fun z hz => hzero z (hsub hz)
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) (Metric.ball s₀ r) := hf'd.div hfd hne
  obtain ⟨L, hL0, hLd⟩ := (hq.isExactOn_ball).with_val_at s₀ 0
  refine ⟨L, hL0, hLd, ?_⟩
  have hs₀ : s₀ ∈ Metric.ball s₀ r := Metric.mem_ball_self hr
  have hP : ∀ x ∈ Metric.ball s₀ r, HasDerivAt (fun y => f y * Complex.exp (-L y)) 0 x := by
    intro x hx
    have hfx : HasDerivAt f (deriv f x) x :=
      (hfd.differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt
    have hE : HasDerivAt (fun y => Complex.exp (-L y)) (Complex.exp (-L x) * -(deriv f x / f x)) x :=
      (hLd x hx).neg.cexp
    have h := hfx.mul hE
    have hc : f x * (deriv f x / f x) = deriv f x := mul_div_cancel₀ _ (hne x hx)
    convert h using 1
    linear_combination (Complex.exp (-L x)) * hc
  have hPd : DifferentiableOn ℂ (fun y => f y * Complex.exp (-L y)) (Metric.ball s₀ r) :=
    fun x hx => (hP x hx).differentiableAt.differentiableWithinAt
  have hPderiv : Set.EqOn (deriv (fun y => f y * Complex.exp (-L y))) 0 (Metric.ball s₀ r) :=
    fun x hx => (hP x hx).deriv
  intro z hz
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ r).isPreconnected hPd hPderiv
    hz hs₀
  beta_reduce at hconst
  rw [hL0, neg_zero, Complex.exp_zero, mul_one] at hconst
  have hn := congrArg norm hconst
  rw [norm_mul, Complex.norm_exp, Complex.neg_re] at hn
  have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr (hne s₀ hs₀)
  have hb := hbound z (hsub hz)
  have hexp : Real.exp (-(L z).re) * Real.exp ((L z).re) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hfz : ‖f z‖ = ‖f s₀‖ * Real.exp ((L z).re) := by
    calc ‖f z‖ = ‖f z‖ * (Real.exp (-(L z).re) * Real.exp ((L z).re)) := by rw [hexp, mul_one]
      _ = (‖f z‖ * Real.exp (-(L z).re)) * Real.exp ((L z).re) := by ring
      _ = ‖f s₀‖ * Real.exp ((L z).re) := by rw [hn]
  rw [hfz] at hb
  have h2 : ‖f s₀‖ * Real.exp ((L z).re) ≤ ‖f s₀‖ * Real.exp M := by
    have e : Real.exp M * ‖f s₀‖ = ‖f s₀‖ * Real.exp M := mul_comm _ _
    linarith
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h2 hpos)

/-- **Landau's lemma, zero-free case**: if `f` is analytic and zero-free on `|z − s₀| ≤ r` and
`‖f z‖ ≤ e^M ‖f s₀‖` there, then `‖f'/f(s₀)‖ ≤ 2M/r`. -/
theorem landau_zeroFree_disc_logDeriv_le (f : ℂ → ℂ) (s₀ : ℂ) (r M : ℝ)
    (hr : 0 < r) (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall s₀ r))
    (hzero : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ r, ‖f z‖ ≤ Real.exp M * ‖f s₀‖) :
    ‖deriv f s₀ / f s₀‖ ≤ 2 * M / r := by
  obtain ⟨L, hL0, hLd, hLre⟩ := landau_log_primitive f s₀ r M hr hf hzero hbound
  have hs₀ : s₀ ∈ Metric.ball s₀ r := Metric.mem_ball_self hr
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  have har : 2 * M < a * r := (div_lt_iff₀ hr).mp ha
  obtain ⟨M', hM'def⟩ : ∃ M' : ℝ, M' = a * r / 2 := ⟨_, rfl⟩
  have hMM' : M < M' := by rw [hM'def]; linarith
  have hM'pos : 0 < M' := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = ((2 * M' : ℝ) : ℂ) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hcdef]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hden : ∀ z ∈ Metric.ball s₀ r, c - L z ≠ 0 := by
    intro z hz h
    have h1 := congrArg Complex.re h
    rw [Complex.sub_re, hcdef, Complex.ofReal_re, Complex.zero_re] at h1
    have h2 := hLre z hz
    linarith
  have hLdiff : ∀ z ∈ Metric.ball s₀ r, HasDerivAt (fun y => c - L y) (0 - deriv f z / f z) z :=
    fun z hz => (hasDerivAt_const z c).sub (hLd z hz)
  have hw : ∀ z ∈ Metric.ball s₀ r, HasDerivAt (fun y => L y / (c - L y))
      ((deriv f z / f z * (c - L z) - L z * (0 - deriv f z / f z)) / (c - L z) ^ 2) z :=
    fun z hz => (hLd z hz).div (hLdiff z hz) (hden z hz)
  have hwd : DifferentiableOn ℂ (fun y => L y / (c - L y)) (Metric.ball s₀ r) :=
    fun z hz => (hw z hz).differentiableAt.differentiableWithinAt
  have hw0 : (fun y => L y / (c - L y)) s₀ = 0 := by simp [hL0]
  have hmaps : Set.MapsTo (fun y => L y / (c - L y)) (Metric.ball s₀ r)
      (Metric.closedBall ((fun y => L y / (c - L y)) s₀) 1) := by
    intro z hz
    show L z / (c - L z) ∈ Metric.closedBall ((fun y => L y / (c - L y)) s₀) 1
    rw [hw0, Metric.mem_closedBall, dist_zero_right, norm_div]
    have h1 : ‖L z‖ ≤ ‖c - L z‖ := by
      rw [hcdef]
      exact norm_le_norm_two_mul_sub_of_re_le hM'pos.le (by linarith [hLre z hz])
    have h2 : 0 < ‖c - L z‖ := norm_pos_iff.mpr (hden z hz)
    rw [div_le_one h2]
    exact h1
  have hS := Complex.norm_deriv_le_div_of_mapsTo_ball hwd hmaps hr
  rw [(hw s₀ hs₀).deriv, hL0, sub_zero, zero_mul, sub_zero, pow_two, mul_div_mul_right _ _ hc0,
    norm_div] at hS
  have hcn : ‖c‖ = 2 * M' := by
    rw [hcdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 2 * M' by linarith)]
  rw [hcn, div_le_div_iff₀ (show (0 : ℝ) < 2 * M' by linarith) hr] at hS
  have hfin : ‖deriv f s₀ / f s₀‖ * r ≤ a * r := by
    have e : 2 * M' = a * r := by rw [hM'def]; ring
    linarith
  exact le_of_mul_le_mul_right hfin hr

end AST.LEFM.RH
