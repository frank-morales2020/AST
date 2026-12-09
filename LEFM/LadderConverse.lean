import AST.VonKochRH
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.Convex

/-!
# AST.LEFM — the converse of the ladder (version 32)

For every Dirichlet character `χ ≠ 1` and `1/2 ≤ θ ≤ 1`: if `L(s, χ) ≠ 0` on `Re s > θ`, then
`ψ(x, χ) = O(x^{θ+ε})` for every `ε > 0` (`rung_of_zeroFree`). The route is the one of V27–V29, for `L(s, χ)` and `θ`:

* `L(s, χ) = Σ Q(n+1)((n+1)^{-s} − (n+2)^{-s})` on `Re s > 1/2`, `Q` the bounded partial sums of `χ` (Abel summation
  and the identity theorem), so `‖L(s, χ)‖ ≤ N K ‖s‖` there (`lc_L_eq_G`, `lc_L_norm_le`); `|L(2+it, χ)| ≥ 1/3`.
* Landau's primitive, Borel–Carathéodory and the Cauchy estimate: `L'/L = O(|t|^ε)` on `θ + ε ≤ σ ≤ 2`
  (`lc_logDeriv_small`, for any `f` with these properties).
* The smoothed Perron formula of V29 for a general coefficient, shifted to `Re s = θ + ε` (`lc_smoothed_bound`), and
  the weight removed with `δ = n^{θ−1}`, using `Λ(k) ≤ log k` on `(n, (1+δ)n]` (`lc_unsmooth`).

Also: the low zeros `|Im ρ| < 2` of `L(s, χ)` stay off `Re s = 1` (`lowZeros_chi`).
-/

open Complex MeasureTheory Filter Topology Set Metric

namespace AST.LEFM.RH

theorem lc_logDeriv_le_log (f : ℂ → ℂ) {θ B' : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hB' : 1 ≤ B')
    (hd : ∀ z : ℂ, θ < z.re → DifferentiableAt ℂ f z) (hz : ∀ z : ℂ, θ < z.re → f z ≠ 0)
    (hc2 : ∀ t : ℝ, (1 : ℝ) / 3 ≤ ‖f (2 + (t : ℂ) * Complex.I)‖)
    (hg : ∀ z : ℂ, θ < z.re → ‖f z‖ ≤ B' * ‖z‖)
    (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, θ + ε ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖deriv f s / f s‖ ≤ 48 / ε ^ 2 * (A + Real.log |s.im|) := by
  set B : ℝ := B' with hBdef
  have hB : 1 ≤ B := hB'
  refine ⟨Real.log (9 * B), Real.log_nonneg (by linarith), fun s hs1 hs2 hs3 => ?_⟩
  set t : ℝ := s.im with htdef
  set c : ℂ := 2 + (t : ℂ) * Complex.I with hcdef
  set R : ℝ := 2 - θ - ε / 2 with hRdef
  have hR : 0 < R := by linarith
  have hct : c.re = 2 ∧ c.im = t := by constructor <;> simp [hcdef]
  have htpos : 0 < |t| := by linarith
  set M : ℝ := Real.log (9 * B * |t|) with hMdef
  have h3Bt : 1 < 9 * B * |t| := by nlinarith
  have hM : 0 < M := Real.log_pos h3Bt
  have hexpM : Real.exp M = 9 * B * |t| := Real.exp_log (by linarith)
  -- points of the closed disc
  have hdisc : ∀ z ∈ closedBall c R, θ + ε / 2 ≤ z.re ∧ 1 / 2 ≤ |z.im| ∧ ‖z‖ ≤ 3 * |t| := by
    intro z hz
    have hzc : ‖z - c‖ ≤ R := by simpa [dist_eq_norm] using hz
    have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
    have him : |(z - c).im| ≤ ‖z - c‖ := Complex.abs_im_le_norm _
    have hre' : (z - c).re = z.re - 2 := by simp [hcdef]
    have him' : (z - c).im = z.im - t := by simp [hcdef]
    rw [hre'] at hre
    rw [him'] at him
    have hcn : ‖c‖ ≤ 2 + |t| := by
      have := Complex.norm_le_abs_re_add_abs_im c
      rw [hct.1, hct.2] at this
      simpa using this
    refine ⟨?_, ?_, ?_⟩
    · have := (abs_le.mp (hre.trans hzc)).1
      linarith
    · have h1 := abs_sub_abs_le_abs_sub t z.im
      have h2 : |t - z.im| = |z.im - t| := abs_sub_comm _ _
      linarith
    · have h4 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
        calc ‖z‖ = ‖c + (z - c)‖ := by congr 1; ring
          _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
      linarith
  have hU : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hanalytic : AnalyticOnNhd ℂ f (closedBall c R) :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (hd z hz).differentiableWithinAt) hU).mono
      (fun z hz => show θ < z.re by linarith [(hdisc z hz).1])
  have hzero : ∀ z ∈ closedBall c R, f z ≠ 0 := fun z hzb => hz z (by linarith [(hdisc z hzb).1])
  have hc0 : (1 : ℝ) / 3 ≤ ‖f c‖ := hc2 t
  have hbound : ∀ z ∈ closedBall c R, ‖f z‖ ≤ Real.exp M * ‖f c‖ := by
    intro z hz
    obtain ⟨hzre, _, hzn⟩ := hdisc z hz
    have hz2 : ‖f z‖ ≤ B * |t| * 3 := by
      have := hg z (by linarith)
      nlinarith [norm_nonneg z]
    rw [hexpM]
    have h3B : (0 : ℝ) ≤ 9 * B * |t| := mul_nonneg (by linarith) (abs_nonneg t)
    have hprod := mul_le_mul_of_nonneg_left hc0 h3B
    nlinarith [hprod, hz2]
  obtain ⟨L, hL0, hLd, hLre⟩ := landau_log_primitive f c R M hR hanalytic hzero hbound
  -- Borel–Carathéodory for `w ↦ L (c + w)`
  have hBC : ∀ w : ℂ, ‖w‖ < R → ‖L (c + w)‖ ≤ 2 * M * ‖w‖ / (R - ‖w‖) := by
    intro w hw
    have hmem : ∀ v : ℂ, v ∈ ball (0 : ℂ) R → c + v ∈ ball c R := by
      intro v hv
      have : ‖v‖ < R := by simpa using hv
      simpa [dist_eq_norm] using this
    have hdiff : DifferentiableOn ℂ (fun v : ℂ => L (c + v)) (ball (0 : ℂ) R) := by
      intro v hv
      exact ((hLd (c + v) (hmem v hv)).comp_const_add c v).differentiableAt.differentiableWithinAt
    have hmaps : Set.MapsTo (fun v : ℂ => L (c + v)) (ball (0 : ℂ) R) {z : ℂ | z.re ≤ M} := by
      intro v hv
      exact hLre (c + v) (hmem v hv)
    have h0 : (fun v : ℂ => L (c + v)) 0 = 0 := by simp [hL0]
    have hwb : w ∈ ball (0 : ℂ) R := by simpa using hw
    exact Complex.borelCaratheodory_zero hM hdiff hmaps hR hwb h0
  -- the Cauchy estimate at `s`
  have hsc : ‖s - c‖ ≤ 2 - θ - ε := by
    have := Complex.norm_le_abs_re_add_abs_im (s - c)
    have hre' : (s - c).re = s.re - 2 := by simp [hcdef]
    have him' : (s - c).im = 0 := by simp [hcdef, htdef]
    rw [hre', him', abs_zero, add_zero, abs_of_nonpos (show s.re - 2 ≤ 0 by linarith)] at this
    linarith
  have hsball : s ∈ ball c R := by
    show dist s c < R
    rw [dist_eq_norm]
    linarith
  have hρ : (0 : ℝ) < ε / 4 := by linarith
  have hcl : closedBall s (ε / 4) ⊆ ball c R := by
    intro w hw
    have hw' : dist w s ≤ ε / 4 := hw
    show dist w c < R
    have := dist_triangle w s c
    rw [dist_eq_norm s c] at this
    linarith
  have hdiffL : DifferentiableOn ℂ L (ball c R) := fun z hz => (hLd z hz).differentiableAt.differentiableWithinAt
  have hcont : DiffContOnCl ℂ L (ball s (ε / 4)) := hdiffL.diffContOnCl_ball hcl
  have hsphere : ∀ w ∈ sphere s (ε / 4), ‖L w‖ ≤ 2 * M * R / (ε / 4) := by
    intro w hw
    have hws : dist w s = ε / 4 := hw
    have hx : ‖w - c‖ ≤ R - ε / 4 := by
      have := dist_triangle w s c
      rw [dist_eq_norm w c, dist_eq_norm s c] at this
      linarith
    have hx0 : 0 ≤ ‖w - c‖ := norm_nonneg _
    have hwR : ‖w - c‖ < R := by linarith
    have h1 := hBC (w - c) hwR
    have hcw : c + (w - c) = w := by ring
    rw [hcw] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by linarith) hρ]
    have h2 : ‖w - c‖ * (ε / 4) ≤ R * (R - ‖w - c‖) :=
      mul_le_mul (by linarith) (by linarith) hρ.le hR.le
    nlinarith [h2, hM]
  have hcauchy : ‖deriv L s‖ ≤ 2 * M * R / (ε / 4) / (ε / 4) := by
    first
      | exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hcont hsphere
      | exact norm_deriv_le_of_forall_mem_sphere_norm_le hρ hcont hsphere
  have hderiv : deriv L s = deriv f s / f s := (hLd s hsball).deriv
  rw [hderiv] at hcauchy
  have hval : 2 * M * R / (ε / 4) / (ε / 4) = 32 * M * R / ε ^ 2 := by
    first
      | (field_simp; ring)
      | field_simp
      | ring
  rw [hval] at hcauchy
  have hR32 : R ≤ 3 / 2 := by linarith
  have hlog : M = Real.log (9 * B) + Real.log |t| := by
    rw [hMdef, Real.log_mul (ne_of_gt (by linarith : (0 : ℝ) < 9 * B)) htpos.ne']
  have h32 : 32 * M * R ≤ 48 * M := by nlinarith [hM, hR32]
  have hfin : 32 * M * R / ε ^ 2 ≤ 48 / ε ^ 2 * (Real.log (9 * B) + Real.log |t|) := by
    rw [← hlog]
    have he : 48 / ε ^ 2 * M = 48 * M / ε ^ 2 := by ring
    rw [he]
    first
      | exact div_le_div_of_nonneg_right h32 (by positivity)
      | gcongr
  exact hcauchy.trans hfin

/-- **The bound, generic form**: `f'/f = O(|t|^ε)` on `θ + ε ≤ σ ≤ 2`, `|t| ≥ 2`. -/
theorem lc_logDeriv_small (f : ℂ → ℂ) {θ B' : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hB' : 1 ≤ B')
    (hd : ∀ z : ℂ, θ < z.re → DifferentiableAt ℂ f z) (hz : ∀ z : ℂ, θ < z.re → f z ≠ 0)
    (hc2 : ∀ t : ℝ, (1 : ℝ) / 3 ≤ ‖f (2 + (t : ℂ) * Complex.I)‖)
    (hg : ∀ z : ℂ, θ < z.re → ‖f z‖ ≤ B' * ‖z‖) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, θ + ε ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖deriv f s / f s‖ ≤ C * |s.im| ^ ε := by
  intro ε hε
  set δ : ℝ := min ε (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨A, hA, hbd⟩ := lc_logDeriv_le_log f hθ0 hθ1 hB' hd hz hc2 hg δ hδ hδ2
  refine ⟨48 / δ ^ 2 * (A + 1 / ε), fun s hs1 hs2 hs3 => ?_⟩
  have h1 := hbd s (by linarith) hs2 hs3
  have ht0 : (0 : ℝ) ≤ |s.im| := abs_nonneg _
  have ht1 : (1 : ℝ) ≤ |s.im| ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hlog : Real.log |s.im| ≤ |s.im| ^ ε / ε := Real.log_le_rpow_div ht0 hε
  have hA' : A ≤ A * |s.im| ^ ε := le_mul_of_one_le_right hA ht1
  have hsum : A + Real.log |s.im| ≤ (A + 1 / ε) * |s.im| ^ ε := by
    have : |s.im| ^ ε / ε = 1 / ε * |s.im| ^ ε := by ring
    rw [this] at hlog
    nlinarith
  have hc : 0 ≤ 48 / δ ^ 2 := by positivity
  calc ‖deriv f s / f s‖ ≤ 48 / δ ^ 2 * (A + Real.log |s.im|) := h1
    _ ≤ 48 / δ ^ 2 * ((A + 1 / ε) * |s.im| ^ ε) := mul_le_mul_of_nonneg_left hsum hc
    _ = 48 / δ ^ 2 * (A + 1 / ε) * |s.im| ^ ε := by ring

/-! ### The smoothed sum for a general coefficient `a` with `‖a n‖ ≤ Λ(n)`-type summability -/

/-- The `n`-th term of the sum side on `Re s = 2`, for a coefficient `a`. -/
noncomputable def lcF2 (a : ℕ → ℂ) (δ x : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term a (vkLine 2 t) n * vkK δ x (vkLine 2 t)

theorem lc_norm_term_line (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term a (vkLine 2 t) n‖ = ‖LSeries.term a (2 : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, vkLine_two_re]; simp

theorem lcF2_bound (a : ℕ → ℂ) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (n : ℕ) (t : ℝ) :
    ‖lcF2 a δ x n t‖ ≤ ‖LSeries.term a (2 : ℂ) n‖ * (x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) *
      (1 + |t|) ^ (-(2 : ℝ)))) := by
  unfold lcF2 vkK
  rw [norm_mul, norm_mul, lc_norm_term_line, vk_cpow_line_norm hx]
  gcongr
  exact vkPhi_line_bound hδ hδ1 (by norm_num) le_rfl t

theorem lcF2_continuous (a : ℕ → ℂ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (n : ℕ) :
    Continuous (lcF2 a δ x n) := by
  unfold lcF2
  refine Continuous.mul ?_ (vkK_line_continuous hδ hx (by norm_num))
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]; exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div (Continuous.const_cpow (vkLine_continuous 2)
      (Or.inl (by exact_mod_cast hn))) (fun t => by
        apply Complex.cpow_ne_zero_iff_of_exponent_ne_zero _ |>.mpr
        · exact_mod_cast hn
        · intro h; have := congrArg Complex.re h; rw [vkLine_re] at this; simp at this)

theorem lcF2_integrable (a : ℕ → ℂ) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (n : ℕ) :
    Integrable (lcF2 a δ x n) :=
  ((vk_dom_integrable (r := 2) (by norm_num) (576 * δ ^ (-(1 : ℝ)))).const_mul
      (‖LSeries.term a (2 : ℂ) n‖ * x ^ (2 : ℝ))).mono'
    (lcF2_continuous a hδ hx n).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      have := lcF2_bound a hδ hδ1 hx n t
      calc _ ≤ _ := this
        _ = _ := by ring)

theorem lc_term_eq (a : ℕ → ℂ) (ha0 : a 0 = 0) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (n : ℕ) :
    a n * ((vkW δ (n / x) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, lcF2 a δ x n t := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [lcF2, LSeries.term_zero, ha0]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpt : ∀ t : ℝ, a n * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-vkLine 2 t) * vkPhi δ (vkLine 2 t))
        = lcF2 a δ x n t := by
      intro t
      rw [vk_cpow_div hn0 hx, Complex.cpow_neg]
      unfold lcF2 vkK
      rw [LSeries.term_of_ne_zero hn]
      push_cast
      ring
    rw [vkW_inversion hδ hδ1 (div_pos hn0 hx), mul_smul_comm, ← integral_const_mul]
    exact congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) (integral_congr_ae (Eventually.of_forall hpt))

theorem lc_sum_eq (a : ℕ → ℂ) (ha0 : a 0 = 0) (hsum : Summable (fun n => ‖LSeries.term a (2 : ℂ) n‖))
    {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) :
    ∑' n : ℕ, a n * ((vkW δ (n / x) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℝ) •
      ∫ t : ℝ, LSeries a (vkLine 2 t) * vkK δ x (vkLine 2 t) := by
  set D : ℝ := ∫ t : ℝ, x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ))) with hD
  have hgi : Integrable (fun t : ℝ => x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)))) :=
    (vk_dom_integrable (r := 2) (by norm_num) (576 * δ ^ (-(1 : ℝ)))).const_mul (x ^ (2 : ℝ))
  have hs : Summable (fun n => ∫ t : ℝ, ‖lcF2 a δ x n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
      (hsum.mul_right D)
    calc ∫ t : ℝ, ‖lcF2 a δ x n t‖ ≤ ∫ t : ℝ, ‖LSeries.term a (2 : ℂ) n‖ *
          (x ^ (2 : ℝ) * (576 * δ ^ (-(1 : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)))) :=
          integral_mono (lcF2_integrable a hδ hδ1 hx n).norm (hgi.const_mul _) (fun t => lcF2_bound a hδ hδ1 hx n t)
      _ = ‖LSeries.term a (2 : ℂ) n‖ * D := by rw [integral_const_mul]
  have hH := hasSum_integral_of_summable_integral_norm (fun n => lcF2_integrable a hδ hδ1 hx n) hs
  have hterm : (fun n : ℕ => a n * ((vkW δ (n / x) : ℝ) : ℂ)) =
      fun n => (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, lcF2 a δ x n t := funext (lc_term_eq a ha0 hδ hδ1 hx)
  rw [hterm, (hH.const_smul ((1 / (2 * Real.pi) : ℝ))).tsum_eq]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  show ∑' n : ℕ, lcF2 a δ x n t = LSeries a (vkLine 2 t) * vkK δ x (vkLine 2 t)
  unfold lcF2
  rw [tsum_mul_right]
  rfl

theorem lc_strip_bound (G : ℂ → ℂ) {θ e KG : ℝ} (hθ : 1 / 2 ≤ θ) (he : 0 < e) (he4 : e ≤ 1 / 2)
    (hKG0 : 0 ≤ KG) (hKG : ∀ s : ℂ, θ + e ≤ s.re → s.re ≤ 2 → ‖G s‖ ≤ KG * (1 + |s.im|) ^ e)
    {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 1 ≤ x) (s : ℂ) (h1 : θ + e ≤ s.re) (h2 : s.re ≤ 2) :
    ‖vkK δ x s * G s‖ ≤ (x ^ s.re * 576 * δ ^ (-(2 * e)) * KG) * (1 + |s.im|) ^ (-(1 + e)) := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < 1 + |s.im| := by positivity
  have hP := vkPhi_norm_le hδ hδ1 (θ := 2 * e) (by linarith) (by linarith) (s := s) (by linarith) h2
  unfold vkK
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hA := hKG s h1 h2
  have hcomb : (1 + |s.im|) ^ (-(1 + 2 * e)) * (1 + |s.im|) ^ e = (1 + |s.im|) ^ (-(1 + e)) := by
    rw [← Real.rpow_add hu]; ring_nf
  calc x ^ s.re * ‖vkPhi δ s‖ * ‖G s‖
      ≤ x ^ s.re * (576 * δ ^ (-(2 * e)) * (1 + |s.im|) ^ (-(1 + 2 * e))) * (KG * (1 + |s.im|) ^ e) := by
        gcongr
    _ = (x ^ s.re * 576 * δ ^ (-(2 * e)) * KG) * ((1 + |s.im|) ^ (-(1 + 2 * e)) * (1 + |s.im|) ^ e) := by ring
    _ = _ := by rw [hcomb]

/-- **The smoothed bound, general form.** If the Dirichlet series of `a` is `G` on `Re s = 2`, `G` is holomorphic on
`Re s > θ` and `O((1+|t|)^e)` on `θ + e ≤ σ ≤ 2`, then `‖Σ a(n) φ_δ(n/x)‖ ≤ B x^{θ+e} δ^{−2e}`. -/
theorem lc_smoothed_bound (a : ℕ → ℂ) (ha0 : a 0 = 0) (hsum : Summable (fun n => ‖LSeries.term a (2 : ℂ) n‖))
    (G : ℂ → ℂ) {θ e KG : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he4 : e ≤ 1 / 2)
    (hLG : ∀ t : ℝ, LSeries a (vkLine 2 t) = G (vkLine 2 t))
    (hGd : ∀ s : ℂ, θ < s.re → DifferentiableAt ℂ G s)
    (hKG0 : 0 ≤ KG) (hKG : ∀ s : ℂ, θ + e ≤ s.re → s.re ≤ 2 → ‖G s‖ ≤ KG * (1 + |s.im|) ^ e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x δ : ℝ, 1 ≤ x → 0 < δ → δ ≤ 1 →
      ‖∑' n : ℕ, a n * ((vkW δ (n / x) : ℝ) : ℂ)‖ ≤ B * x ^ (θ + e) * δ ^ (-(2 * e)) := by
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + e)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun t => by positivity
  refine ⟨1 / (2 * Real.pi) * (576 * KG * J), by positivity, ?_⟩
  intro x δ hx hδ hδ1
  have hx0 : 0 < x := by linarith
  set σ0 : ℝ := θ + e with hσ0
  set f : ℂ → ℂ := fun s => vkK δ x s * G s with hf
  have hfa : ∀ s : ℂ, θ < s.re → DifferentiableAt ℂ f s := by
    intro s hre
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hx0.ne'))
    have h2 := vkPhi_differentiableAt hδ (s := s) (by linarith)
    exact (h1.mul h2).mul (hGd s hre)
  have hfd : DifferentiableOn ℂ f {s : ℂ | σ0 ≤ s.re ∧ s.re ≤ 2} := fun s hs =>
    (hfa s (by linarith [hs.1])).differentiableWithinAt
  have hbd : ∀ s : ℂ, σ0 ≤ s.re → s.re ≤ 2 →
      ‖f s‖ ≤ (x ^ (2 : ℝ) * 576 * δ ^ (-(2 * e)) * KG) * (1 + |s.im|) ^ (-(1 + e)) := by
    intro s h1 h2
    refine (lc_strip_bound G hθ he he4 hKG0 hKG hδ hδ1 hx s h1 h2).trans ?_
    gcongr
  have hshift := vk_shift f (a := σ0) (b := 2) (by linarith) (by linarith : (1 : ℝ) < 1 + e) hfd hbd
  have hline : ∀ t : ℝ, ‖f (vkLine σ0 t)‖ ≤ (x ^ σ0 * 576 * δ ^ (-(2 * e)) * KG) * (1 + |t|) ^ (-(1 + e)) := by
    intro t
    have := lc_strip_bound G hθ he he4 hKG0 hKG hδ hδ1 hx (vkLine σ0 t) (by rw [vkLine_re])
      (by rw [vkLine_re]; linarith)
    rwa [vkLine_re, vkLine_im] at this
  have hnorm : ‖∫ t : ℝ, f (vkLine σ0 t)‖ ≤ (x ^ σ0 * 576 * δ ^ (-(2 * e)) * KG) * J := by
    calc ‖∫ t : ℝ, f (vkLine σ0 t)‖ ≤ ∫ t : ℝ, (x ^ σ0 * 576 * δ ^ (-(2 * e)) * KG) * (1 + |t|) ^ (-(1 + e)) :=
          norm_integral_le_of_norm_le (vk_dom_integrable (r := 1 + e) (by linarith) _)
            (Eventually.of_forall hline)
      _ = _ := by rw [integral_const_mul]
  rw [lc_sum_eq a ha0 hsum hδ hδ1 hx0]
  have h2pi : 0 < 1 / (2 * Real.pi) := by positivity
  rw [norm_smul, Real.norm_of_nonneg h2pi.le]
  have heq : (∫ t : ℝ, LSeries a (vkLine 2 t) * vkK δ x (vkLine 2 t)) = ∫ t : ℝ, f (vkLine σ0 t) := by
    rw [hshift]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hf]
    rw [hLG t, mul_comm]
  rw [heq]
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, f (vkLine σ0 t)‖
      ≤ 1 / (2 * Real.pi) * ((x ^ σ0 * 576 * δ ^ (-(2 * e)) * KG) * J) := by gcongr
    _ = _ := by ring

/-- **The strip bound for `−f'/f`** from the generic `|t|^ε` bound and compactness. -/
theorem lc_G_bound (f : ℂ → ℂ) {θ e : ℝ} (hθ : 1 / 2 ≤ θ) (he : 0 < e)
    (hd : ∀ z : ℂ, θ < z.re → DifferentiableAt ℂ f z) (hz : ∀ z : ℂ, θ < z.re → f z ≠ 0)
    (hld : ∃ C : ℝ, ∀ s : ℂ, θ + e ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| → ‖deriv f s / f s‖ ≤ C * |s.im| ^ e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, θ + e ≤ s.re → s.re ≤ 2 → ‖-deriv f s / f s‖ ≤ K * (1 + |s.im|) ^ e := by
  obtain ⟨C, hC⟩ := hld
  have hU : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfan : AnalyticOnNhd ℂ f {z : ℂ | θ < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz' => (hd z hz').differentiableWithinAt) hU
  have hGc : ContinuousOn (fun s => -deriv f s / f s) {z : ℂ | θ < z.re} := by
    intro z hz'
    exact (((hfan z hz').deriv.continuousAt.neg).div (hd z hz').continuousAt (hz z hz')).continuousWithinAt
  have hcomp : IsCompact (Icc (θ + e) 2 ×ℂ Icc (-2 : ℝ) 2) := isCompact_Icc.reProdIm isCompact_Icc
  have hsub : Icc (θ + e) 2 ×ℂ Icc (-2 : ℝ) 2 ⊆ {z : ℂ | θ < z.re} := by
    intro s hs
    rw [mem_reProdIm] at hs
    show θ < s.re
    linarith [hs.1.1]
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hGc.mono hsub)
  refine ⟨max C 0 + max M 0, by positivity, ?_⟩
  intro s h1 h2
  have hu : 1 ≤ (1 + |s.im|) ^ e := Real.one_le_rpow (by linarith [abs_nonneg s.im]) he.le
  by_cases ht : 2 ≤ |s.im|
  · rw [neg_div, norm_neg]
    calc _ ≤ C * |s.im| ^ e := hC s h1 h2 ht
      _ ≤ max C 0 * |s.im| ^ e := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * (1 + |s.im|) ^ e := by gcongr; linarith
      _ ≤ (max C 0 + max M 0) * (1 + |s.im|) ^ e := by
          have := le_max_right M 0
          nlinarith
  · push Not at ht
    have hmem : s ∈ Icc (θ + e) 2 ×ℂ Icc (-2 : ℝ) 2 := by
      rw [mem_reProdIm]
      exact ⟨⟨h1, h2⟩, ⟨by linarith [neg_abs_le s.im], by linarith [le_abs_self s.im]⟩⟩
    calc ‖-deriv f s / f s‖ ≤ M := hM s hmem
      _ ≤ max M 0 * 1 := by simp
      _ ≤ (max C 0 + max M 0) * (1 + |s.im|) ^ e := by
          have := le_max_right C 0
          have := le_max_right M 0
          nlinarith

/-! ### Removing the weight for `ψ(x, χ)` and the converse of the ladder -/

theorem lc_Icc_eq_Ioc (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- `‖Σ a(k) φ_δ(k/m) − Σ_{k ≤ m} a(k)‖ ≤ δ m log(2m)` when `‖a k‖ ≤ Λ(k)` and `a 0 = 0`. -/
theorem lc_unsmooth (a : ℕ → ℂ) (ha0 : a 0 = 0)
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
  rw [tsum_eq_sum hzero, lc_Icc_eq_Ioc, lc_Icc_eq_Ioc,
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

section LFun

variable {N : ℕ} [NeZero N]

/-- `Q(n) = Σ_{1 ≤ m ≤ n} χ(m)`. -/
noncomputable def lcQ (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := ∑ k ∈ Finset.range n, χ ((k + 1 : ℕ) : ZMod N)

theorem lcQ_succ (χ : DirichletCharacter ℂ N) (n : ℕ) :
    lcQ χ (n + 1) = lcQ χ n + χ ((n + 1 : ℕ) : ZMod N) := Finset.sum_range_succ _ _

theorem lc_period_sum (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range N, χ ((n + k + 1 : ℕ) : ZMod N) = 0 := by
  rw [Finset.sum_range (fun k => χ ((n + k + 1 : ℕ) : ZMod N))]
  have hbij : Function.Bijective (fun k : Fin N => ((n + (k : ℕ) + 1 : ℕ) : ZMod N)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ?_, by simp [ZMod.card]⟩
    simp only at hab
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    have h1 : (n + (a : ℕ) + 1) % N = (n + 1 + (a : ℕ)) % N := by ring_nf
    have h2 : (n + (b : ℕ) + 1) % N = (n + 1 + (b : ℕ)) % N := by ring_nf
    rw [h1, h2] at hab
    have := Nat.ModEq.add_left_cancel' (n + 1) hab
    exact Fin.ext (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
      exact this)
  rw [Fintype.sum_bijective _ hbij (fun k : Fin N => χ ((n + (k : ℕ) + 1 : ℕ) : ZMod N)) (fun a => χ a)
    (fun _ => rfl)]
  exact MulChar.sum_eq_zero_of_ne_one hχ

theorem lcQ_add (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) : lcQ χ (n + N) = lcQ χ n := by
  unfold lcQ
  rw [Finset.sum_range_add]
  have := lc_period_sum χ hχ n
  simp only [add_assoc] at this ⊢
  rw [this, add_zero]

theorem lcQ_norm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) : ‖lcQ χ n‖ ≤ N := by
  have hper : ∀ q r : ℕ, lcQ χ (r + q * N) = lcQ χ r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← add_assoc, lcQ_add χ hχ, ih]
  have hsmall : ∀ r : ℕ, r ≤ N → ‖lcQ χ r‖ ≤ N := by
    intro r hr
    unfold lcQ
    calc ‖∑ k ∈ Finset.range r, χ ((k + 1 : ℕ) : ZMod N)‖
        ≤ ∑ k ∈ Finset.range r, ‖χ ((k + 1 : ℕ) : ZMod N)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
      _ = r := by simp
      _ ≤ N := by exact_mod_cast hr
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [← Nat.mod_add_div' n N, hper]
  exact hsmall _ (Nat.mod_lt n hN).le

/-- `f_m(s) = m^{-s}` for the real `m`. -/
noncomputable def lcF (m : ℕ) (s : ℂ) : ℂ := (((m : ℕ) : ℝ) : ℂ) ^ (-s)

/-- **Abel summation**, finite form. -/
theorem lc_abel (χ : DirichletCharacter ℂ N) (s : ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range M, χ ((n + 1 : ℕ) : ZMod N) * lcF (n + 1) s =
      lcQ χ M * lcF (M + 1) s + ∑ n ∈ Finset.range M, lcQ χ (n + 1) * (lcF (n + 1) s - lcF (n + 2) s) := by
  induction M with
  | zero => simp [lcQ]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, lcQ_succ]
    ring

/-- The Abel terms. -/
noncomputable def lcT (χ : DirichletCharacter ℂ N) (n : ℕ) (s : ℂ) : ℂ :=
  lcQ χ (n + 1) * (lcF (n + 1) s - lcF (n + 2) s)

/-- `G(s) = Σ_n Q(n+1)((n+1)^{-s} − (n+2)^{-s})`. -/
noncomputable def lcG (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := ∑' n : ℕ, lcT χ n s

theorem lcT_norm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖lcT χ n s‖ ≤ N * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := zg_cpow_sub_le (((n + 1 : ℕ) : ℝ)) ha s hs0 (by linarith) (((n + 1 : ℕ) : ℝ) + 1)
    ⟨by linarith, le_rfl⟩
  have hc : (((n + 2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  unfold lcT lcF
  rw [norm_mul, hc, norm_sub_rev]
  have h3 : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le
    · have : (1 : ℕ) ≤ n + 1 := by omega
      exact_mod_cast this
    · linarith
  calc ‖lcQ χ (n + 1)‖ * ‖((((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)‖
      ≤ N * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) * ((((n + 1 : ℕ) : ℝ) + 1) - ((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul (lcQ_norm_le χ hχ _) h (norm_nonneg _) (by positivity)
    _ = N * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring
    _ ≤ N * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by gcongr

theorem lcT_differentiable (χ : DirichletCharacter ℂ N) (n : ℕ) : Differentiable ℂ (lcT χ n) := by
  intro z
  have h1 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact_mod_cast this.ne'
  have h2 : (((n + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    exact_mod_cast this.ne'
  unfold lcT lcF
  exact ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))).const_mul _

theorem lcG_differentiableAt (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (lcG χ) s := by
  set U : Set ℂ := {z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | ‖z‖ < ‖s‖ + 1} with hUdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨hs, by show ‖s‖ < ‖s‖ + 1; linarith⟩
  have hd : DifferentiableOn ℂ (lcG χ) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n : ℕ => lcT χ n)
      (u := fun n : ℕ => N * (‖s‖ + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))
      (summable_shift_rpow.mul_left _)
      (fun n z _ => (lcT_differentiable χ n z).differentiableWithinAt) hU ?_
    intro n z hz
    refine (lcT_norm_le χ hχ n (le_of_lt hz.1)).trans ?_
    have hz3 : ‖z‖ ≤ ‖s‖ + 1 := le_of_lt hz.2
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have hN0 : (0 : ℝ) ≤ N := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz3 hN0) this
  exact hd.differentiableAt (hU.mem_nhds hsU)

theorem lcT_summable (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    Summable (fun n => lcT χ n s) :=
  Summable.of_norm_bounded (summable_shift_rpow.mul_left (N * ‖s‖)) (fun n => lcT_norm_le χ hχ n hs)

/-- On `Re s > 1`, `L(s, χ) = G(s)`. -/
theorem lc_L_eq_G_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = lcG χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsum : LSeriesSummable (fun n => χ n) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hH : HasSum (fun n : ℕ => LSeries.term (fun n => χ n) s (n + 1)) (LSeries (fun n => χ n) s) := by
    have := hsum.hasSum
    rw [← hasSum_nat_add_iff' 1] at this
    simpa [LSeries.term_zero, LSeries] using this
  have hterm : ∀ n : ℕ, LSeries.term (fun n => χ n) s (n + 1) = χ ((n + 1 : ℕ) : ZMod N) * lcF (n + 1) s := by
    intro n
    rw [LSeries.term_of_ne_zero (by omega)]
    unfold lcF
    rw [Complex.cpow_neg]
    push_cast
    ring
  have hlim1 := hH.tendsto_sum_nat
  simp only [hterm] at hlim1
  -- the boundary term tends to `0`
  have hb : Tendsto (fun M : ℕ => lcQ χ M * lcF (M + 1) s) atTop (𝓝 0) := by
    have hbd : ∀ M : ℕ, ‖lcQ χ M * lcF (M + 1) s‖ ≤ N * ((M + 1 : ℕ) : ℝ) ^ (-s.re) := by
      intro M
      unfold lcF
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
      exact mul_le_mul_of_nonneg_right (lcQ_norm_le χ hχ M) (Real.rpow_nonneg (by positivity) _)
    have ht : Tendsto (fun M : ℕ => (N : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) atTop atTop := by
        have := tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
        refine this.congr (fun M => ?_)
        push_cast; ring
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp h1).const_mul (N : ℝ)
      simpa using this
    exact squeeze_zero_norm hbd ht
  have hlim2 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, lcT χ n s) atTop (𝓝 (lcG χ s)) :=
    (lcT_summable χ hχ (by linarith)).hasSum.tendsto_sum_nat
  have hlim3 := hb.add hlim2
  rw [zero_add] at hlim3
  have heq : (fun M : ℕ => ∑ n ∈ Finset.range M, χ ((n + 1 : ℕ) : ZMod N) * lcF (n + 1) s) =
      fun M => lcQ χ M * lcF (M + 1) s + ∑ n ∈ Finset.range M, lcT χ n s := by
    funext M; rw [lc_abel]; rfl
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim3

/-- **The continuation**: `L(s, χ) = G(s)` on `Re s > 1/2`, `χ ≠ 1`. -/
theorem lc_L_eq_G (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s = lcG χ s := by
  set U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    DifferentiableOn.analyticOnNhd (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hUo
  have hG : AnalyticOnNhd ℂ (lcG χ) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (lcG_differentiableAt χ hχ hz).differentiableWithinAt) hUo
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ U := by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] lcG χ := by
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {w : ℂ | 1 < w.re} by show (1 : ℝ) < (2 : ℂ).re; norm_num)]
      with w hw
    exact lc_L_eq_G_one χ hχ hw
  exact hL.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt (1 / 2)).isPreconnected h2 hev hs

/-- **Growth**: `‖L(s, χ)‖ ≤ N K ‖s‖` on `Re s > 1/2`. -/
theorem lc_L_norm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ N * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) * ‖s‖ := by
  rw [lc_L_eq_G χ hχ hs]
  unfold lcG
  have hb := fun n => lcT_norm_le χ hχ n (le_of_lt hs)
  calc ‖∑' n : ℕ, lcT χ n s‖ ≤ ∑' n : ℕ, (N : ℝ) * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) :=
        tsum_of_norm_bounded (summable_shift_rpow.mul_left _).hasSum hb
    _ = N * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) * ‖s‖ := by rw [tsum_mul_left]; ring

/-- **`|L(2 + it, χ)| ≥ 1/3`.** -/
theorem lc_L_norm_ge_two (χ : DirichletCharacter ℂ N) (t : ℝ) :
    (1 : ℝ) / 3 ≤ ‖DirichletCharacter.LFunction χ (2 + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := 2 + (t : ℂ) * Complex.I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  have hs : 1 < s.re := by rw [hre]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsum : LSeriesSummable (fun n => χ n) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have h1sum : Summable (fun n => LSeries.term (fun n => χ n) s (n + 1)) := (summable_nat_add_iff 1).mpr hsum
  have hsplit : LSeries (fun n => χ n) s = 1 + ∑' n : ℕ, LSeries.term (fun n => χ n) s (n + 2) := by
    calc LSeries (fun n => χ n) s = ∑' n, LSeries.term (fun n => χ n) s n := rfl
      _ = LSeries.term (fun n => χ n) s 0 + ∑' n, LSeries.term (fun n => χ n) s (n + 1) := hsum.tsum_eq_zero_add
      _ = LSeries.term (fun n => χ n) s 0 + (LSeries.term (fun n => χ n) s (0 + 1) +
            ∑' n, LSeries.term (fun n => χ n) s (n + 1 + 1)) := by rw [h1sum.tsum_eq_zero_add]
      _ = 1 + ∑' n : ℕ, LSeries.term (fun n => χ n) s (n + 2) := by
          rw [LSeries.term_zero, zero_add, zero_add, LSeries.term_of_ne_zero one_ne_zero]
          simp only [Nat.cast_one, map_one, one_cpow, div_one]
  have hg : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    have hr : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2 = 1 := by
      simp [Finset.sum_range_succ]
    rw [hr] at h
    exact h
  have hbd : ∀ n : ℕ, ‖LSeries.term (fun n => χ n) s (n + 2)‖ ≤ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq, if_neg (by omega), hre]
    have hp : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) = ((n + 2 : ℕ) : ℝ) ^ 2 := by norm_cast
    rw [this]
    exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (by positivity)
  have htail := tsum_of_norm_bounded hg hbd
  have hpi : Real.pi ^ 2 / 6 - 1 < 2 / 3 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  rw [hsplit]
  have hT := norm_sub_le (1 + ∑' n : ℕ, LSeries.term (fun n => χ n) s (n + 2))
    (∑' n : ℕ, LSeries.term (fun n => χ n) s (n + 2))
  simp only [add_sub_cancel_right, norm_one] at hT
  linarith

/-- **The converse of the ladder.** For every Dirichlet character `χ ≠ 1` and `1/2 ≤ θ ≤ 1`: if `L(s, χ) ≠ 0` for
`Re s > θ`, then `ψ(x, χ) = O(x^{θ+ε})` for every `ε > 0`. With `zeroFreeRight_of_psiThetaBound` (V20) every rung of
the ladder is an equivalence. -/
theorem rung_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1)
    (hZ : ∀ s : ℂ, θ < s.re → DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ (θ + ε) := by
  intro ε hε
  set e : ℝ := min (ε / 2) (1 / 4) with hedef
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he4 : e ≤ 1 / 4 := min_le_right _ _
  have he2 : 2 * e ≤ ε := by have := min_le_left (ε / 2) (1 / 4); linarith
  set f : ℂ → ℂ := DirichletCharacter.LFunction χ with hfdef
  set K : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) with hKdef
  have hK : 0 ≤ K := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  set B' : ℝ := max 1 (N * K) with hB'def
  have hd : ∀ z : ℂ, θ < z.re → DifferentiableAt ℂ f z :=
    fun z _ => DirichletCharacter.differentiable_LFunction hχ z
  have hg : ∀ z : ℂ, θ < z.re → ‖f z‖ ≤ B' * ‖z‖ := by
    intro z hz
    refine (lc_L_norm_le χ hχ (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hld := lc_logDeriv_small f hθ hθ1 (le_max_left _ _) hd hZ (lc_L_norm_ge_two χ) hg e he
  obtain ⟨KG, hKG0, hKG⟩ := lc_G_bound f hθ he hd hZ hld
  -- the coefficient and its Dirichlet series
  set a : ℕ → ℂ := fun n => χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) with hadef
  have ha0 : a 0 = 0 := by simp [hadef]
  have hle : ∀ k : ℕ, ‖a k‖ ≤ ArithmeticFunction.vonMangoldt k := by
    intro k
    simp only [hadef, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ‖χ k‖ * ArithmeticFunction.vonMangoldt k ≤ 1 * ArithmeticFunction.vonMangoldt k :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := one_mul _
  have hsum : Summable (fun n => ‖LSeries.term a (2 : ℂ) n‖) :=
    summable_norm_iff.mpr (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by norm_num))
  set G : ℂ → ℂ := fun s => -deriv f s / f s with hGdef
  have hLG : ∀ t : ℝ, LSeries a (vkLine 2 t) = G (vkLine 2 t) := by
    intro t
    have hre : 1 < (vkLine 2 t).re := by rw [vkLine_re]; norm_num
    have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
    simp only [hGdef, hfdef]
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre,
      DirichletCharacter.LFunction_eq_LSeries χ hre]
    exact h
  have hU : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfan : AnalyticOnNhd ℂ f {z : ℂ | θ < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz' => (hd z hz').differentiableWithinAt) hU
  have hGd : ∀ s : ℂ, θ < s.re → DifferentiableAt ℂ G s := fun s hs =>
    (((hfan s hs).deriv.differentiableAt).neg).div (hd s hs) (hZ s hs)
  obtain ⟨B, hB0, hB⟩ := lc_smoothed_bound a ha0 hsum G hθ hθ1 he (by linarith) hLG hGd hKG0 hKG
  refine ⟨B + 2 + 1 / e, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set δ : ℝ := (m : ℝ) ^ (θ - 1) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hm0 _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
  have hδm : δ * m = (m : ℝ) ^ θ := by
    rw [hδdef, ← Real.rpow_add_one hm0.ne']; ring_nf
  have hδe : δ ^ (-(2 * e)) ≤ (m : ℝ) ^ e := by
    rw [hδdef, ← Real.rpow_mul hm0.le]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by nlinarith)
  have hS := hB m δ hm1 hδ0 hδ1
  have hU' := lc_unsmooth a ha0 hle hδ0 hδ1 hm
  have hpsi : psiChi χ m = ∑ k ∈ Finset.Icc 1 m, a k := rfl
  have hlog2 : Real.log (2 * m) ≤ 1 + (m : ℝ) ^ e / e := by
    rw [Real.log_mul (by norm_num) hm0.ne']
    have h1 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h2 : Real.log m ≤ (m : ℝ) ^ e / e := Real.log_le_rpow_div hm0.le he
    linarith
  have hme : (1 : ℝ) ≤ (m : ℝ) ^ e := Real.one_le_rpow hm1 he.le
  have hP1 : (m : ℝ) ^ (θ + e) * (m : ℝ) ^ e ≤ (m : ℝ) ^ (θ + ε) := by
    rw [← Real.rpow_add hm0]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hP2 : (m : ℝ) ^ θ * (m : ℝ) ^ e ≤ (m : ℝ) ^ (θ + ε) := by
    rw [← Real.rpow_add hm0]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hθpos : 0 ≤ (m : ℝ) ^ θ := by positivity
  have hθe : (m : ℝ) ^ θ ≤ (m : ℝ) ^ (θ + ε) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hSb : ‖∑' k : ℕ, a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ)‖ ≤ B * (m : ℝ) ^ (θ + ε) := by
    calc _ ≤ B * (m : ℝ) ^ (θ + e) * δ ^ (-(2 * e)) := hS
      _ ≤ B * (m : ℝ) ^ (θ + e) * (m : ℝ) ^ e := by gcongr
      _ = B * ((m : ℝ) ^ (θ + e) * (m : ℝ) ^ e) := by ring
      _ ≤ B * (m : ℝ) ^ (θ + ε) := by gcongr
  have hUb : δ * m * Real.log (2 * m) ≤ (2 + 1 / e) * (m : ℝ) ^ (θ + ε) := by
    rw [hδm]
    calc (m : ℝ) ^ θ * Real.log (2 * m) ≤ (m : ℝ) ^ θ * (1 + (m : ℝ) ^ e / e) := by gcongr
      _ = (m : ℝ) ^ θ + 1 / e * ((m : ℝ) ^ θ * (m : ℝ) ^ e) := by ring
      _ ≤ (m : ℝ) ^ (θ + ε) + 1 / e * (m : ℝ) ^ (θ + ε) := by gcongr
      _ ≤ (2 + 1 / e) * (m : ℝ) ^ (θ + ε) := by
          have : 0 ≤ (m : ℝ) ^ (θ + ε) := by positivity
          nlinarith
  rw [hpsi]
  have htri : ‖∑ k ∈ Finset.Icc 1 m, a k‖ ≤ ‖∑' k : ℕ, a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ)‖ +
      ‖(∑' k : ℕ, a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ)) - ∑ k ∈ Finset.Icc 1 m, a k‖ := by
    have := norm_sub_le (∑' k : ℕ, a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ))
      ((∑' k : ℕ, a k * ((vkW δ (k / (m : ℝ)) : ℝ) : ℂ)) - ∑ k ∈ Finset.Icc 1 m, a k)
    rw [sub_sub_cancel] at this
    exact this
  calc ‖∑ k ∈ Finset.Icc 1 m, a k‖ ≤ B * (m : ℝ) ^ (θ + ε) + (2 + 1 / e) * (m : ℝ) ^ (θ + ε) := by
        linarith [htri, hSb, hU'.trans hUb]
    _ = (B + 2 + 1 / e) * (m : ℝ) ^ (θ + ε) := by ring

/-- **The low zeros of `L(s, χ)` stay off `Re s = 1`.** For `χ ≠ 1` there is `δ > 0` with `Re ρ ≤ 1 − δ` for every zero
`ρ` with `|Im ρ| < 2`: `L` is continuous and has no zero on `Re s ≥ 1` (Mathlib), and the zeros in the compact
rectangle `[0, 1] × [−2, 2]` attain a largest real part, which is `< 1`. -/
theorem lowZeros_chi (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → |ρ.im| < 2 → ρ.re ≤ 1 - δ := by
  have hcont : Continuous (DirichletCharacter.LFunction χ) :=
    (DirichletCharacter.differentiable_LFunction hχ).continuous
  have hne : ∀ s : ℂ, 1 ≤ s.re → DirichletCharacter.LFunction χ s ≠ 0 :=
    fun s hs => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs
  set Z : Set ℂ := (Icc (0 : ℝ) 1 ×ℂ Icc (-2 : ℝ) 2) ∩ (DirichletCharacter.LFunction χ) ⁻¹' {0} with hZ
  have hZc : IsCompact Z :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_right (isClosed_singleton.preimage hcont)
  by_cases hZe : Z.Nonempty
  · obtain ⟨ρ₀, hρ₀Z, hmax⟩ := hZc.exists_isMaxOn hZe Complex.continuous_re.continuousOn
    have hρ₀1 : ρ₀.re < 1 := by
      by_contra h
      push Not at h
      exact hne ρ₀ h hρ₀Z.2
    refine ⟨min (1 / 2) (1 - ρ₀.re), lt_min (by norm_num) (by linarith), fun ρ hρ him => ?_⟩
    have hm1 := min_le_left (1 / 2 : ℝ) (1 - ρ₀.re)
    have hm2 := min_le_right (1 / 2 : ℝ) (1 - ρ₀.re)
    by_cases hre0 : ρ.re < 0
    · linarith
    · push Not at hre0
      by_cases hre1 : 1 ≤ ρ.re
      · exact absurd hρ (hne ρ hre1)
      · push Not at hre1
        have hρZ : ρ ∈ Z := by
          refine ⟨?_, hρ⟩
          rw [mem_reProdIm]
          exact ⟨⟨hre0, hre1.le⟩, ⟨by linarith [neg_abs_le ρ.im], by linarith [le_abs_self ρ.im]⟩⟩
        have := hmax hρZ
        simp only [mem_setOf_eq] at this
        linarith
  · refine ⟨1 / 2, by norm_num, fun ρ hρ him => ?_⟩
    by_contra hcon
    push Not at hcon
    by_cases hre1 : 1 ≤ ρ.re
    · exact hne ρ hre1 hρ
    · push Not at hre1
      apply hZe
      refine ⟨ρ, ?_, hρ⟩
      rw [mem_reProdIm]
      exact ⟨⟨by linarith, hre1.le⟩, ⟨by linarith [neg_abs_le ρ.im], by linarith [le_abs_self ρ.im]⟩⟩

end LFun

end AST.LEFM.RH
