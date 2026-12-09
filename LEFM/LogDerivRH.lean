import AST.RHEquiv
import AST.ZetaGrowthCont
import AST.LandauZeroFreeDisc
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# AST.LEFM — step 2 of the converse: under RH, `ζ'/ζ` is small to the right of the line (version 28)

Under RH, for every `ε > 0` there is `C` with `‖ζ'(s)/ζ(s)‖ ≤ C |t|^ε` on `1/2 + ε ≤ σ ≤ 2`, `|t| ≥ 2`
(`logDerivSmall_of_RH`). The proof, for `s = σ + it`:

1. `|ζ(2 + it)| ≥ 1/3` (`zeta_norm_ge_re_two`): `ζ − 1 = Σ_{n≥2} n^{−s}` and `Σ_{n≥2} n^{−2} = π²/6 − 1 < 2/3`.
2. On the closed disc `|z − (2+it)| ≤ R`, `R = 3/2 − ε/2`: `ζ` is analytic, has no zero (RH, `zeta_ne_zero_of_RH`),
   and `‖ζ(z)‖ ≤ B|t| ≤ e^M ‖ζ(2+it)‖` with `M = log(3B|t|)` (V27's `riemannZeta_norm_le`).
3. Landau's primitive (V24's `landau_log_primitive`) gives `L` with `L' = ζ'/ζ`, `L(2+it) = 0`, `Re L ≤ M`.
4. Borel–Carathéodory (Mathlib) bounds `‖L‖` on the smaller disc by `8MR/ε`; the Cauchy estimate on the circle
   `|w − s| = ε/4` bounds `‖L'(s)‖ = ‖ζ'/ζ(s)‖` by `(48/ε²) M`; and `log|t| ≤ |t|^ε/ε`.
-/

namespace AST.LEFM.RH

open Metric Filter Topology

/-- **`|ζ(2 + it)| ≥ 1/3`.** -/
theorem zeta_norm_ge_re_two (t : ℝ) : (1 : ℝ) / 3 ≤ ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ := by
  have hre : (2 + (t : ℂ) * Complex.I).re = 2 := by simp
  have hs : 1 < (2 + (t : ℂ) * Complex.I).re := by rw [hre]; norm_num
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ (2 + (t : ℂ) * Complex.I)‖ = ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by simp
    rw [hc, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre, Real.rpow_neg hpos.le, one_div]
  have hsumR : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
    have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
    refine (h0.comp_injective (add_left_injective 1)).congr (fun n => ?_)
    simp [Function.comp]
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + (t : ℂ) * Complex.I)) :=
    Summable.of_norm (hsumR.congr (fun n => (hterm n).symm))
  -- the tail
  have hg : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    have hr : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2 = 1 := by
      simp [Finset.sum_range_succ]
    rw [hr] at h
    exact h
  have htail : ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (2 + (t : ℂ) * Complex.I)‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    refine tsum_of_norm_bounded hg (fun n => le_of_eq ?_)
    rw [hterm (n + 1)]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div]
    first
      | (push_cast; ring_nf)
      | push_cast
      | ring_nf
      | simp
  have hpi : Real.pi ^ 2 / 6 - 1 < 2 / 3 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have hsplit : riemannZeta (2 + (t : ℂ) * Complex.I)
      = 1 + ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (2 + (t : ℂ) * Complex.I) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
    simp
  rw [hsplit]
  have hT := norm_sub_le (1 + ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (2 + (t : ℂ) * Complex.I))
    (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (2 + (t : ℂ) * Complex.I))
  simp only [add_sub_cancel_right, norm_one] at hT
  linarith

/-- `ζ` is analytic away from `s = 1`. -/
theorem zeta_analyticOnNhd_ne_one : AnalyticOnNhd ℂ riemannZeta {z : ℂ | z ≠ 1} :=
  DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne

/-- **Step 2, logarithmic form**: under RH, for `0 < ε ≤ 1/2`,
`‖ζ'/ζ(s)‖ ≤ (48/ε²)(log(3B) + log|t|)` on `1/2 + ε ≤ σ ≤ 2`, `|t| ≥ 2`. -/
theorem logDeriv_zeta_le_log_of_RH (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ 48 / ε ^ 2 * (A + Real.log |s.im|) := by
  set K : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) with hKdef
  have hK : 0 ≤ K := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  set B : ℝ := 1 + 3 * K with hBdef
  have hB : 1 ≤ B := by linarith
  refine ⟨Real.log (3 * B), Real.log_nonneg (by linarith), fun s hs1 hs2 hs3 => ?_⟩
  set t : ℝ := s.im with htdef
  set c : ℂ := 2 + (t : ℂ) * Complex.I with hcdef
  set R : ℝ := 3 / 2 - ε / 2 with hRdef
  have hR : 0 < R := by linarith
  have hct : c.re = 2 ∧ c.im = t := by constructor <;> simp [hcdef]
  have htpos : 0 < |t| := by linarith
  set M : ℝ := Real.log (3 * B * |t|) with hMdef
  have h3Bt : 1 < 3 * B * |t| := by nlinarith
  have hM : 0 < M := Real.log_pos h3Bt
  have hexpM : Real.exp M = 3 * B * |t| := Real.exp_log (by linarith)
  -- points of the closed disc
  have hdisc : ∀ z ∈ closedBall c R, 1 / 2 + ε / 2 ≤ z.re ∧ 1 / 2 ≤ |z.im| ∧ ‖z‖ ≤ 3 * |t| := by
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
  have hne1 : ∀ z ∈ closedBall c R, z ≠ 1 := by
    intro z hz h
    have := (hdisc z hz).2.1
    rw [h] at this
    norm_num at this
  have hanalytic : AnalyticOnNhd ℂ riemannZeta (closedBall c R) :=
    zeta_analyticOnNhd_ne_one.mono (fun z hz => hne1 z hz)
  have hzero : ∀ z ∈ closedBall c R, riemannZeta z ≠ 0 := by
    intro z hz
    exact zeta_ne_zero_of_RH hRH (by linarith [(hdisc z hz).1])
  have hc0 : (1 : ℝ) / 3 ≤ ‖riemannZeta c‖ := zeta_norm_ge_re_two t
  have hbound : ∀ z ∈ closedBall c R, ‖riemannZeta z‖ ≤ Real.exp M * ‖riemannZeta c‖ := by
    intro z hz
    obtain ⟨hzre, hzim, hzn⟩ := hdisc z hz
    have hz1 := riemannZeta_norm_le (by linarith : 1 / 2 < z.re) (hne1 z hz)
    rw [← hKdef] at hz1
    have hz1n : 1 / 2 ≤ ‖z - 1‖ := by
      have := Complex.abs_im_le_norm (z - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
      linarith
    have hinv : 1 / ‖z - 1‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hKz : ‖z‖ * K ≤ 3 * |t| * K := mul_le_mul_of_nonneg_right hzn hK
    have hz2 : ‖riemannZeta z‖ ≤ B * |t| := by
      rw [hBdef]
      nlinarith [hz1, hinv, hKz]
    rw [hexpM]
    have h3B : (0 : ℝ) ≤ 3 * B * |t| := mul_nonneg (by linarith) (abs_nonneg t)
    have hprod := mul_le_mul_of_nonneg_left hc0 h3B
    linarith [hprod, hz2]
  obtain ⟨L, hL0, hLd, hLre⟩ := landau_log_primitive riemannZeta c R M hR hanalytic hzero hbound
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
  have hsc : ‖s - c‖ ≤ 3 / 2 - ε := by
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
  have hderiv : deriv L s = deriv riemannZeta s / riemannZeta s := (hLd s hsball).deriv
  rw [hderiv] at hcauchy
  have hval : 2 * M * R / (ε / 4) / (ε / 4) = 32 * M * R / ε ^ 2 := by
    first
      | (field_simp; ring)
      | field_simp
      | ring
  rw [hval] at hcauchy
  have hR32 : R ≤ 3 / 2 := by linarith
  have hlog : M = Real.log (3 * B) + Real.log |t| := by
    rw [hMdef, Real.log_mul (ne_of_gt (by linarith : (0 : ℝ) < 3 * B)) htpos.ne']
  have h32 : 32 * M * R ≤ 48 * M := by nlinarith [hM, hR32]
  have hfin : 32 * M * R / ε ^ 2 ≤ 48 / ε ^ 2 * (Real.log (3 * B) + Real.log |t|) := by
    rw [← hlog]
    have he : 48 / ε ^ 2 * M = 48 * M / ε ^ 2 := by ring
    rw [he]
    first
      | exact div_le_div_of_nonneg_right h32 (by positivity)
      | gcongr
  exact hcauchy.trans hfin

/-- **Step 2 of the converse**: under RH, `ζ'/ζ = O(|t|^ε)` on `1/2 + ε ≤ σ ≤ 2`, `|t| ≥ 2`, for every `ε > 0`. -/
theorem logDerivSmall_of_RH (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * |s.im| ^ ε := by
  intro ε hε
  set δ : ℝ := min ε (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨A, hA, hbd⟩ := logDeriv_zeta_le_log_of_RH hRH δ hδ hδ2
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
  calc ‖deriv riemannZeta s / riemannZeta s‖ ≤ 48 / δ ^ 2 * (A + Real.log |s.im|) := h1
    _ ≤ 48 / δ ^ 2 * ((A + 1 / ε) * |s.im| ^ ε) := mul_le_mul_of_nonneg_left hsum hc
    _ = 48 / δ ^ 2 * (A + 1 / ε) * |s.im| ^ ε := by ring

end AST.LEFM.RH
