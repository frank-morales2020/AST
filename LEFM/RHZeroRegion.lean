import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# AST.LEFM — the 3-4-1 inequality for the logarithmic derivative, and the zero-free region (version 22)

Every classical zero-free region for `ζ` and for Dirichlet `L`-functions starts from one inequality: for `σ > 1`,

  `3 Re(−ζ'/ζ)(σ) + 4 Re(−L'/L)(σ + it, χ) + Re(−L'/L)(σ + 2it, χ²) ≥ 0`,

because each Dirichlet coefficient is `Λ(n) n^{−σ} (3 + 4 Re v + Re v²)` with `‖v‖ ≤ 1`, and
`3 + 4x + x² − y² ≥ 2 (1 + x)² ≥ 0` when `x² + y² ≤ 1`. This file proves it for `ζ` and for every Dirichlet
character, and then proves the de la Vallée Poussin argument itself: three analytic bounds on `−ζ'/ζ` near `Re s = 1`
(the pole at `1`, the size at `σ + 2iγ`, and Landau's bound at a zero) give a zero-free region
`Re ρ ≤ 1 − c / log |Im ρ|` with an explicit `c`. The three bounds are classical; they are stated here as
hypotheses (`PoleBound`, `ShiftBound`, `ZeroBound`) and are the open steps of the blueprint.
-/

namespace AST.LEFM.RH

/-- The von Mangoldt sequence, as complex numbers. -/
local notation "vmC" => (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))

/-- **The 3-4-1 inequality on the unit disc**: `3a + 4 Re(a v) + Re(a v²) ≥ 0` for real `a ≥ 0` and `‖v‖ ≤ 1`. -/
theorem three_four_one_disc (a v : ℂ) (ha : a.im = 0) (ha0 : 0 ≤ a.re) (hv : ‖v‖ ≤ 1) :
    0 ≤ 3 * a.re + 4 * (a * v).re + (a * v ^ 2).re := by
  have hn : v.re * v.re + v.im * v.im ≤ 1 := by
    have h0 : 0 ≤ ‖v‖ := norm_nonneg v
    have h1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    exact h1
  have e1 : (a * v).re = a.re * v.re := by
    rw [Complex.mul_re, ha]
    ring
  have e2 : (a * v ^ 2).re = a.re * (v.re * v.re - v.im * v.im) := by
    rw [sq, Complex.mul_re, Complex.mul_re, ha]
    ring
  rw [e1, e2]
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hn), mul_nonneg ha0 (sq_nonneg (1 + v.re))]

/-- On the real axis the terms of `−ζ'/ζ` are real and non-negative. -/
theorem term_vonMangoldt_real (σ : ℝ) (n : ℕ) :
    (LSeries.term vmC (σ : ℂ) n).im = 0 ∧ 0 ≤ (LSeries.term vmC (σ : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hc : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n), Complex.ofReal_natCast]
    have e : LSeries.term vmC (σ : ℂ) n
        = ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
      simp only [LSeries.term_of_ne_zero hn]
      rw [hc, Complex.ofReal_div]
    rw [e, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)⟩

/-- Moving up the line: the term at `σ + k·it` is the term at `σ` times `(n^{it})^{−k}`. -/
theorem term_shift (f : ℕ → ℂ) (σ t : ℝ) (k : ℕ) (n : ℕ) :
    LSeries.term f ((σ : ℂ) + (k : ℂ) * ((t : ℂ) * Complex.I)) n
      = LSeries.term f (σ : ℂ) n * (((n : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹) ^ k := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn',
      Complex.cpow_nat_mul, inv_pow, div_mul_eq_div_div]
    exact div_eq_mul_inv _ _

/-- `‖n^{−it}‖ = 1`. -/
theorem norm_inv_cpow_I (n : ℕ) (hn : n ≠ 0) (t : ℝ) : ‖((n : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹‖ = 1 := by
  rw [norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

/-- A twisted term factors: the coefficient `g(n) Λ(n)` gives `g(n)` times the term of `Λ`. -/
theorem term_twist (g : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun m : ℕ => g m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) s n
      = g n * LSeries.term vmC s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn]
    exact mul_div_assoc _ _ _

theorem re_shift (σ t : ℝ) (k : ℕ) : ((σ : ℂ) + (k : ℂ) * ((t : ℂ) * Complex.I)).re = σ := by
  simp

theorem summable_vonMangoldt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => (LSeries.term vmC s n).re) (LSeries vmC s).re :=
  Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum

theorem summable_twist_re {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => (LSeries.term (fun m : ℕ => χ m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) s n).re)
      (LSeries (fun m : ℕ => χ m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) s).re := by
  have h : LSeriesSummable (fun m : ℕ => χ m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) s := by
    first
      | exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
      | exact (LSeriesSummable_congr s (fun _ => rfl)).mp
          (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)
  exact Complex.hasSum_re h.hasSum

/-- **The 3-4-1 inequality for `−ζ'/ζ`**, as a Dirichlet series: for `σ > 1` and every real `t`,
`3 Re F(σ) + 4 Re F(σ + it) + Re F(σ + 2it) ≥ 0` with `F(s) = Σ Λ(n) n^{−s}`. -/
theorem three_four_one_vonMangoldt (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (LSeries vmC (σ : ℂ)).re + 4 * (LSeries vmC ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      + (LSeries vmC ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)).re := by
  have e1 : (σ : ℂ) + (t : ℂ) * Complex.I = (σ : ℂ) + ((1 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) := by first | (push_cast; ring) | push_cast | simp
  have e2 : (σ : ℂ) + 2 * (t : ℂ) * Complex.I = (σ : ℂ) + ((2 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) := by first | (push_cast; ring) | push_cast | simp
  rw [e1, e2]
  have hs : ∀ k : ℕ, 1 < ((σ : ℂ) + (k : ℂ) * ((t : ℂ) * Complex.I)).re := fun k => by rw [re_shift]; exact hσ
  have h0 : HasSum (fun n => (LSeries.term vmC (σ : ℂ) n).re) (LSeries vmC (σ : ℂ)).re :=
    summable_vonMangoldt_re (by rw [Complex.ofReal_re]; exact hσ)
  have hc := ((h0.mul_left 3).add ((summable_vonMangoldt_re (hs 1)).mul_left 4)).add
    (summable_vonMangoldt_re (hs 2))
  refine HasSum.nonneg (fun n => ?_) hc
  show 0 ≤ 3 * (LSeries.term vmC (σ : ℂ) n).re
    + 4 * (LSeries.term vmC ((σ : ℂ) + ((1 : ℕ) : ℂ) * ((t : ℂ) * Complex.I)) n).re
    + (LSeries.term vmC ((σ : ℂ) + ((2 : ℕ) : ℂ) * ((t : ℂ) * Complex.I)) n).re
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_shift, term_shift, pow_one]
    obtain ⟨him, hre⟩ := term_vonMangoldt_real σ n
    exact three_four_one_disc _ _ him hre (norm_inv_cpow_I n hn t).le

/-- **The 3-4-1 inequality for `−ζ'/ζ`**, in Mathlib's `riemannZeta`. -/
theorem three_four_one_logDeriv_zeta (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re
      + 4 * (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) / riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      + (-deriv riemannZeta ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) / riemannZeta ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)).re := by
  have h := three_four_one_vonMangoldt σ t hσ
  have h1 : 1 < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; exact hσ
  have h2 : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
  have h3 : 1 < ((σ : ℂ) + 2 * (t : ℂ) * Complex.I).re := by simpa using hσ
  rwa [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h2,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h3] at h

/-- **The 3-4-1 inequality for Dirichlet `L`-functions**: for every Dirichlet character `χ`, `σ > 1` and real `t`,
`3 Re F(σ) + 4 Re F_χ(σ + it) + Re F_{χ²}(σ + 2it) ≥ 0`, where `F_ψ(s) = Σ ψ(n) Λ(n) n^{−s}`. -/
theorem three_four_one_twist {N : ℕ} (χ : DirichletCharacter ℂ N) (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (LSeries vmC (σ : ℂ)).re
      + 4 * (LSeries (fun m : ℕ => χ m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      + (LSeries (fun m : ℕ => (χ ^ 2) m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
          ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)).re := by
  have e1 : (σ : ℂ) + (t : ℂ) * Complex.I = (σ : ℂ) + ((1 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) := by first | (push_cast; ring) | push_cast | simp
  have e2 : (σ : ℂ) + 2 * (t : ℂ) * Complex.I = (σ : ℂ) + ((2 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) := by first | (push_cast; ring) | push_cast | simp
  rw [e1, e2]
  have hs : ∀ k : ℕ, 1 < ((σ : ℂ) + (k : ℂ) * ((t : ℂ) * Complex.I)).re := fun k => by rw [re_shift]; exact hσ
  have h0 : HasSum (fun n => (LSeries.term vmC (σ : ℂ) n).re) (LSeries vmC (σ : ℂ)).re :=
    summable_vonMangoldt_re (by rw [Complex.ofReal_re]; exact hσ)
  have hc := ((h0.mul_left 3).add ((summable_twist_re χ (hs 1)).mul_left 4)).add
    (summable_twist_re (χ ^ 2) (hs 2))
  refine HasSum.nonneg (fun n => ?_) hc
  show 0 ≤ 3 * (LSeries.term vmC (σ : ℂ) n).re
    + 4 * (LSeries.term (fun m : ℕ => χ m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
        ((σ : ℂ) + ((1 : ℕ) : ℂ) * ((t : ℂ) * Complex.I)) n).re
    + (LSeries.term (fun m : ℕ => (χ ^ 2) m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
        ((σ : ℂ) + ((2 : ℕ) : ℂ) * ((t : ℂ) * Complex.I)) n).re
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_shift, term_shift, term_twist, term_twist, pow_one]
    obtain ⟨him, hre⟩ := term_vonMangoldt_real σ n
    have hw := norm_inv_cpow_I n hn t
    have hu : ‖χ (n : ZMod N)‖ ≤ 1 := by
      first
        | exact χ.norm_le_one _
        | exact DirichletCharacter.norm_le_one χ _
    have hsq : (χ ^ 2) (n : ZMod N) = χ (n : ZMod N) ^ 2 := MulChar.pow_apply' χ two_ne_zero _
    have huw : ‖χ (n : ZMod N) * ((n : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹‖ ≤ 1 := by
      rw [norm_mul, hw, mul_one]
      exact hu
    have key := three_four_one_disc (LSeries.term vmC (σ : ℂ) n)
      (χ (n : ZMod N) * ((n : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹) him hre huw
    have f1 : χ (n : ZMod N) * LSeries.term vmC (σ : ℂ) n * ((n : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹
        = LSeries.term vmC (σ : ℂ) n * (χ (n : ZMod N) * ((n : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹) := by ring
    have f2 : (χ ^ 2) (n : ZMod N) * LSeries.term vmC (σ : ℂ) n * ((n : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹ ^ 2
        = LSeries.term vmC (σ : ℂ) n * (χ (n : ZMod N) * ((n : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹) ^ 2 := by
      rw [hsq]
      ring
    rw [f1, f2]
    exact key

/-- `Re F(s)`, `F(s) = Σ Λ(n) n^{−s} = −ζ'/ζ(s)` for `Re s > 1`. -/
noncomputable def ReLD (s : ℂ) : ℝ := (LSeries vmC s).re

/-- Analytic input 1 (the pole at `1`): `Re F(σ) ≤ 1/(σ − 1) + A` for `1 < σ ≤ 2`. -/
def PoleBound (A : ℝ) : Prop :=
  ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ReLD (σ : ℂ) ≤ 1 / (σ - 1) + A

/-- Analytic input 2 (away from the real axis): `Re F(σ + it) ≤ B log |t|` for `1 < σ ≤ 2`, `|t| ≥ 2`. -/
def ShiftBound (B : ℝ) : Prop :=
  ∀ σ t : ℝ, 1 < σ → σ ≤ 2 → 2 ≤ |t| → ReLD ((σ : ℂ) + (t : ℂ) * Complex.I) ≤ B * Real.log |t|

/-- Analytic input 3 (Landau's bound at a zero `ρ = β + iγ`):
`Re F(σ + iγ) ≤ D log |γ| − 1/(σ − β)` for `1 < σ ≤ 2`, `|γ| ≥ 2`. -/
def ZeroBound (D : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 2 ≤ |ρ.im| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    ReLD ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) ≤ D * Real.log |ρ.im| - 1 / (σ - ρ.re)

/-- The de la Vallée Poussin region with constant `c`: every zero `ρ` with `|Im ρ| ≥ 2` has
`Re ρ ≤ 1 − c / log |Im ρ|`. -/
def ZeroFreeRegion (c : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 2 ≤ |ρ.im| → ρ.re ≤ 1 - c / Real.log |ρ.im|

/-- The 3-4-1 inequality in the form used by the region. -/
theorem three_four_one_ReLD (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * ReLD (σ : ℂ) + 4 * ReLD ((σ : ℂ) + (t : ℂ) * Complex.I) + ReLD ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) :=
  three_four_one_vonMangoldt σ t hσ

/-- Every zero of `ζ` has `Re ρ < 1` (Mathlib). -/
theorem re_lt_one_of_zeta_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) : ρ.re < 1 := by
  by_contra h
  push_neg at h
  exact riemannZeta_ne_zero_of_one_le_re h hz

theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h' : (1 : ℝ) / 2 < 0.6931471803 := by norm_num
  linarith

/-- **The de la Vallée Poussin argument**: the three analytic bounds give the zero-free region
`Re ρ ≤ 1 − c / log |Im ρ|` with `c = 1/(14 K)`, `K = 3|A|/log 2 + 4|D| + 2|B| + 1`. -/
theorem zeroFreeRegion_of_bounds {A B D : ℝ} (hA : PoleBound A) (hB : ShiftBound B) (hD : ZeroBound D) :
    ∃ c : ℝ, 0 < c ∧ ZeroFreeRegion c := by
  have hl2 := half_lt_log_two
  have hl2pos : 0 < Real.log 2 := by linarith
  set K : ℝ := 3 * |A| / Real.log 2 + 4 * |D| + 2 * |B| + 1 with hK
  have hA0 : 0 ≤ 3 * |A| / Real.log 2 := div_nonneg (by positivity) hl2pos.le
  have hK1 : 1 ≤ K := by
    have := abs_nonneg D
    have := abs_nonneg B
    linarith
  have hKpos : 0 < K := by linarith
  have hK0 : K ≠ 0 := hKpos.ne'
  refine ⟨1 / (14 * K), div_pos one_pos (by linarith), ?_⟩
  intro ρ hz hγ
  have hβ := re_lt_one_of_zeta_zero hz
  set γ := ρ.im with hγdef
  set β := ρ.re with hβdef
  set L := Real.log |γ| with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hγ
  have hL : 0 < L := by linarith
  have hL0 : L ≠ 0 := hL.ne'
  have hKL : 0 < K * L := mul_pos hKpos hL
  have hLhalf : 1 / 2 < L := by linarith
  have h2KL : 1 ≤ 2 * K * L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK1) (le_of_lt (sub_pos.mpr hLhalf))]
  have h2KLpos : 0 < 2 * K * L := by linarith
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = 1 + 1 / (2 * K * L) := ⟨_, rfl⟩
  have hinv : 0 < 1 / (2 * K * L) := one_div_pos.mpr h2KLpos
  have hinv1 : 1 / (2 * K * L) ≤ 1 := by
    rw [div_le_one h2KLpos]
    exact h2KL
  have hσ1 : 1 < σ := by rw [hσdef]; linarith
  have hσ2 : σ ≤ 2 := by rw [hσdef]; linarith
  have hx : 0 < σ - β := by linarith
  have hx0 : σ - β ≠ 0 := hx.ne'
  -- the four inequalities
  have h341 := three_four_one_ReLD σ γ hσ1
  have hP := hA σ hσ1 hσ2
  have hZ := hD ρ hz hγ σ hσ1 hσ2
  rw [← hγdef, ← hβdef, ← hLdef] at hZ
  have h2γ : 2 ≤ |2 * γ| := by
    rw [abs_mul, abs_two]
    linarith
  have hS := hB σ (2 * γ) hσ1 hσ2 h2γ
  have e2 : (σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I = (σ : ℂ) + 2 * (γ : ℂ) * Complex.I := by first | (push_cast; ring) | push_cast | simp
  rw [e2] at hS
  -- bounding the constants by multiples of L
  have hγ0 : γ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hγ
    linarith
  have hlog2γ : Real.log |2 * γ| = Real.log 2 + L := by
    rw [abs_mul, abs_two, Real.log_mul (two_ne_zero : (2 : ℝ) ≠ 0) (abs_ne_zero.mpr hγ0)] <;> rfl
  have hS' : B * Real.log |2 * γ| ≤ 2 * |B| * L := by
    rw [hlog2γ]
    have h1 : B * (Real.log 2 + L) ≤ |B| * (Real.log 2 + L) :=
      mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
    have h2 : |B| * (Real.log 2 + L) ≤ |B| * (2 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg B)
    linarith
  have hA' : 3 * A ≤ 3 * |A| / Real.log 2 * L := by
    have h1 : 1 ≤ L / Real.log 2 := by rw [le_div_iff₀ hl2pos]; linarith
    have h2 : |A| ≤ |A| * (L / Real.log 2) := le_mul_of_one_le_right (abs_nonneg A) h1
    have h3 : 3 * |A| / Real.log 2 * L = 3 * (|A| * (L / Real.log 2)) := by ring
    rw [h3]
    linarith [le_abs_self A]
  have hD' : D * L ≤ |D| * L := mul_le_mul_of_nonneg_right (le_abs_self D) hL.le
  have hpole : 1 / (σ - 1) = 2 * K * L := by
    rw [hσdef, add_sub_cancel_left, one_div_one_div]
  have hKLexp : K * L = 3 * |A| / Real.log 2 * L + 4 * |D| * L + 2 * |B| * L + L := by
    rw [hK]
    ring
  -- 4/(σ − β) ≤ 7 K L
  have hq : 4 * (1 / (σ - β)) ≤ 7 * (K * L) := by
    rw [hpole] at hP
    linarith
  have hq' : 4 ≤ 7 * (K * L) * (σ - β) := by
    have h1 : 4 * (1 / (σ - β)) * (σ - β) ≤ 7 * (K * L) * (σ - β) :=
      mul_le_mul_of_nonneg_right hq hx.le
    have h2 : 4 * (1 / (σ - β)) * (σ - β) = 4 := by
      rw [one_div, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    linarith
  have hm : K * L * (1 / (2 * K * L)) = 1 / 2 := by
    rw [mul_one_div, div_eq_iff h2KLpos.ne']
    ring
  have h7 : 1 ≤ 14 * (K * L) * (1 - β) := by
    have e : 7 * (K * L) * (σ - β) = 7 * (K * L) * (1 - β) + 7 * (K * L * (1 / (2 * K * L))) := by
      rw [hσdef]
      ring
    rw [e, hm] at hq'
    linarith
  have hfin : 1 / (14 * K) / L ≤ 1 - β := by
    rw [div_div, div_le_iff₀ (show (0 : ℝ) < 14 * K * L by linarith)]
    linarith
  linarith

end AST.LEFM.RH
