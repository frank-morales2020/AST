import AST.RHBlockBound
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.LinearCombination

/-!
# AST.LEFM — RH from the analytic continuation of `-ζ'/ζ` (version 12)

If `-ζ'/ζ` (equal to the L-series of `Λ` for `Re s > 1`) continues analytically from `Re s > 2` to the
region `Re s > 1/2`, `s ≠ 1`, then `ζ` has no zero with `Re s > 1/2`, and RH follows through the tail
reformulation already proved in `RHTail`.

Proof: on each of two convex regions `U±` (they avoid `s = 1` and every point with `1/2 < Re s < 1`
lies in one of them), `ζ' + G ζ` vanishes for `Re s > 2`, hence on `U±` by the identity theorem. At a
zero `ρ` of order `m ≥ 1`, `ζ'` has order `m - 1`, while `-G ζ` has order at least `m`: impossible.
-/

namespace AST.LEFM.RH

/-- `Re s > 1/2` with the pole `s = 1` removed. -/
def halfPlaneMinusOne : Set ℂ := {s | 1 / 2 < s.re ∧ s ≠ 1}

/-- `-ζ'/ζ` continues analytically from `Re s > 2` to `Re s > 1/2`, `s ≠ 1`. -/
def LogDerivContinues : Prop :=
  ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G halfPlaneMinusOne ∧
    ∀ s : ℂ, 2 < s.re → G s = - deriv riemannZeta s / riemannZeta s

/-- Upper region: `Re s > 1/2` and `Im s > Re s - 1`. -/
def regionUp : Set ℂ := {s | 1 / 2 < s.re ∧ s.re - 1 < s.im}

/-- Lower region: `Re s > 1/2` and `-Im s > Re s - 1`. -/
def regionDown : Set ℂ := {s | 1 / 2 < s.re ∧ s.re - 1 < -s.im}

theorem mem_halfPlaneMinusOne {s : ℂ} : s ∈ halfPlaneMinusOne ↔ 1 / 2 < s.re ∧ s ≠ 1 := Iff.rfl

theorem mem_regionUp {s : ℂ} : s ∈ regionUp ↔ 1 / 2 < s.re ∧ s.re - 1 < s.im := Iff.rfl

theorem mem_regionDown {s : ℂ} : s ∈ regionDown ↔ 1 / 2 < s.re ∧ s.re - 1 < -s.im := Iff.rfl

theorem isOpen_regionUp : IsOpen regionUp := by
  show IsOpen ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s.re - 1 < s.im})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.sub continuous_const) Complex.continuous_im)

theorem isOpen_regionDown : IsOpen regionDown := by
  show IsOpen ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s.re - 1 < -s.im})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.sub continuous_const) Complex.continuous_im.neg)

/-- A convex combination of two positive numbers with nonnegative weights summing to one is positive. -/
theorem convex_comb_pos {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
  rcases ha.eq_or_lt with h | h
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1]
    linarith
  · have h1 := mul_pos h hu
    have h2 := mul_nonneg hb hv.le
    linarith

theorem convex_regionUp : Convex ℝ regionUp := by
  intro x hx y hy a b ha hb hab
  simp only [regionUp, Set.mem_setOf_eq] at hx hy ⊢
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have e2 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [e1, e2]
  constructor
  · have := convex_comb_pos ha hb hab (by linarith [hx.1] : 0 < x.re - 1 / 2)
      (by linarith [hy.1] : 0 < y.re - 1 / 2)
    linarith
  · have := convex_comb_pos ha hb hab (by linarith [hx.2] : 0 < x.im - (x.re - 1))
      (by linarith [hy.2] : 0 < y.im - (y.re - 1))
    linarith

theorem convex_regionDown : Convex ℝ regionDown := by
  intro x hx y hy a b ha hb hab
  simp only [regionDown, Set.mem_setOf_eq] at hx hy ⊢
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have e2 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [e1, e2]
  constructor
  · have := convex_comb_pos ha hb hab (by linarith [hx.1] : 0 < x.re - 1 / 2)
      (by linarith [hy.1] : 0 < y.re - 1 / 2)
    linarith
  · have := convex_comb_pos ha hb hab (by linarith [hx.2] : 0 < -x.im - (x.re - 1))
      (by linarith [hy.2] : 0 < -y.im - (y.re - 1))
    linarith

theorem one_not_mem_regionUp : (1 : ℂ) ∉ regionUp := by
  intro h
  simp only [regionUp, Set.mem_setOf_eq, Complex.one_re, Complex.one_im] at h
  linarith [h.2]

theorem one_not_mem_regionDown : (1 : ℂ) ∉ regionDown := by
  intro h
  simp only [regionDown, Set.mem_setOf_eq, Complex.one_re, Complex.one_im] at h
  linarith [h.2]

/-- The core: if `ζ' = -G ζ` for `Re s > 2` with `G` analytic on a connected open `U` avoiding `1`
(and `U` reaches `Re s > 2`), then `ζ` has no zero in `U`. -/
theorem zeta_ne_zero_of_continuation {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (h1 : (1 : ℂ) ∉ U) {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀ : 2 < z₀.re) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G U)
    (hGeq : ∀ s ∈ U, 2 < s.re → deriv riemannZeta s = -G s * riemannZeta s) :
    ∀ ρ ∈ U, riemannZeta ρ ≠ 0 := by
  have hζ : AnalyticOnNhd ℂ riemannZeta U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro s hs
    exact (differentiableAt_riemannZeta (ne_of_mem_of_not_mem hs h1)).differentiableWithinAt
  have hH : AnalyticOnNhd ℂ (fun s => deriv riemannZeta s + G s * riemannZeta s) U :=
    hζ.deriv.add (hG.mul hζ)
  have hV : IsOpen (U ∩ {s : ℂ | 2 < s.re}) :=
    hUo.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hev : (fun s => deriv riemannZeta s + G s * riemannZeta s) =ᶠ[nhds z₀] 0 := by
    filter_upwards [hV.mem_nhds ⟨hz₀U, hz₀⟩] with s hs
    rw [Pi.zero_apply, hGeq s hs.1 hs.2]
    ring
  have hHU := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀U hev
  intro ρ hρ hzero
  have hne : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hall := hζ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hρ htop
    exact riemannZeta_ne_zero_of_one_lt_re (by linarith : 1 < z₀.re) (hall hz₀U)
  have hd : analyticOrderAt (deriv riemannZeta) ρ + 1 = analyticOrderAt riemannZeta ρ := by
    have h := (hζ ρ hρ).analyticOrderAt_deriv_add_one
    rw [hzero] at h
    simpa using h
  have hderiv_eq : deriv riemannZeta =ᶠ[nhds ρ] fun s => -G s * riemannZeta s := by
    filter_upwards [hUo.mem_nhds hρ] with s hs
    have h0 := hHU hs
    simp only [Pi.zero_apply] at h0
    linear_combination h0
  have hmul : analyticOrderAt (fun s => -G s * riemannZeta s) ρ
      = analyticOrderAt (fun s => -G s) ρ + analyticOrderAt riemannZeta ρ :=
    analyticOrderAt_fun_mul (hG ρ hρ).neg (hζ ρ hρ)
  have hle : analyticOrderAt riemannZeta ρ + 1 ≤ analyticOrderAt riemannZeta ρ := by
    calc analyticOrderAt riemannZeta ρ + 1
        ≤ analyticOrderAt (fun s => -G s) ρ + analyticOrderAt riemannZeta ρ + 1 :=
          add_le_add le_add_self le_rfl
      _ = analyticOrderAt (deriv riemannZeta) ρ + 1 := by
          rw [← hmul, analyticOrderAt_congr hderiv_eq]
      _ = analyticOrderAt riemannZeta ρ := hd
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at hle
  have h2 : n + 1 ≤ n := by exact_mod_cast hle
  omega

/-- **RH from the continuation of `-ζ'/ζ`.** -/
theorem riemannHypothesis_of_logDerivContinues (h : LogDerivContinues) : RiemannHypothesis := by
  obtain ⟨G, hG, hGeq⟩ := h
  have hGeq' : ∀ s : ℂ, 2 < s.re → deriv riemannZeta s = -G s * riemannZeta s := by
    intro s hs
    have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    rw [hGeq s hs]
    first
      | rw [neg_div, neg_neg, div_mul_cancel₀ _ hz]
      | field_simp
  have hsubU : regionUp ⊆ halfPlaneMinusOne := by
    intro s hs
    refine mem_halfPlaneMinusOne.mpr ⟨(mem_regionUp.mp hs).1, fun h => ?_⟩
    subst h
    exact one_not_mem_regionUp hs
  have hsubD : regionDown ⊆ halfPlaneMinusOne := by
    intro s hs
    refine mem_halfPlaneMinusOne.mpr ⟨(mem_regionDown.mp hs).1, fun h => ?_⟩
    subst h
    exact one_not_mem_regionDown hs
  have hzU : (⟨3, 3⟩ : ℂ) ∈ regionUp := mem_regionUp.mpr (by norm_num)
  have hzD : (⟨3, -3⟩ : ℂ) ∈ regionDown := mem_regionDown.mpr (by norm_num)
  have hnz : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
    intro s h1 h2
    rcases le_or_gt 0 s.im with him | him
    · exact zeta_ne_zero_of_continuation isOpen_regionUp convex_regionUp.isPreconnected
        one_not_mem_regionUp hzU (by norm_num) (hG.mono hsubU) (fun t _ ht => hGeq' t ht) s
        (mem_regionUp.mpr ⟨h1, by linarith⟩)
    · exact zeta_ne_zero_of_continuation isOpen_regionDown convex_regionDown.isPreconnected
        one_not_mem_regionDown hzD (by norm_num) (hG.mono hsubD) (fun t _ ht => hGeq' t ht) s
        (mem_regionDown.mpr ⟨h1, by linarith⟩)
  apply riemannHypothesis_iff_tailHypothesis.mpr
  apply tailHypothesis_iff_no_tail_zero_re_gt_half.mpr
  intro s h1 h2 hT
  have hpos : 0 < s.re := by linarith
  exact hnz s h1 h2 ((zeta_eq_zero_iff_tail_eq_zero hpos).mpr hT)

end AST.LEFM.RH
