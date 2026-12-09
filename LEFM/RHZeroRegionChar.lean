import AST.RHZeroRegion
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# AST.LEFM — the pole bound, and the zero-free region for Dirichlet `L`-functions (version 23)

* **`PoleBound` is proved** (`poleBound_exists`): there is `A` with `Re(−ζ'/ζ)(σ) ≤ 1/(σ − 1) + A` on `1 < σ ≤ 2`.
  Near `1` it is Mathlib's `ζ'/ζ(s) + 1/(s − 1) = O(1)` (`log_deriv_riemannZeta_add_inv_sub_bounded`); away from `1`,
  `Σ Λ(n) n^{−σ}` decreases in `σ`. The de la Vallée Poussin region for `ζ` now rests on two analytic inputs only
  (`zeroFreeRegion_of_two_bounds`).
* **The region for every Dirichlet character** (`zeroFreeRegionChi_of_bounds`): from V22's twisted 3-4-1 inequality,
  the pole bound of `ζ`, a shift bound for `χ²` and Landau's bound for `χ`, every zero `ρ` of `L(s, χ)` with
  `|Im ρ| ≥ 2` has `Re ρ ≤ 1 − c / log |Im ρ|`.
-/

namespace AST.LEFM.RH

local notation "vmC" => (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))

/-- On the real axis, the `n`-th term of `−ζ'/ζ` is `Λ(n) / n^σ`. -/
theorem term_vonMangoldt_re (σ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    (LSeries.term vmC (σ : ℂ) n).re = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
  have hc : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n), Complex.ofReal_natCast]
  have e : LSeries.term vmC (σ : ℂ) n = ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    simp only [LSeries.term_of_ne_zero hn]
    rw [hc, Complex.ofReal_div]
  rw [e, Complex.ofReal_re]

/-- `Σ Λ(n) n^{−σ}` decreases in `σ > 1`. -/
theorem reLD_antitone {σ0 σ : ℝ} (h0 : 1 < σ0) (h : σ0 ≤ σ) : ReLD (σ : ℂ) ≤ ReLD (σ0 : ℂ) := by
  have hσ : 1 < σ := lt_of_lt_of_le h0 h
  have hA := summable_vonMangoldt_re (s := (σ : ℂ)) (by rw [Complex.ofReal_re]; exact hσ)
  have hB := summable_vonMangoldt_re (s := (σ0 : ℂ)) (by rw [Complex.ofReal_re]; exact h0)
  refine hasSum_le (fun n => ?_) hA hB
  show (LSeries.term vmC (σ : ℂ) n).re ≤ (LSeries.term vmC (σ0 : ℂ) n).re
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_vonMangoldt_re σ n hn, term_vonMangoldt_re σ0 n hn]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hp0 : 0 < (n : ℝ) ^ σ0 := Real.rpow_pos_of_pos (by linarith) σ0
    have hle : (n : ℝ) ^ σ0 ≤ (n : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hn1 h
    first
      | exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hp0 hle
      | exact div_le_div_of_le_left ArithmeticFunction.vonMangoldt_nonneg hp0 hle

/-- `Re F(σ) = −Re(ζ'/ζ)(σ)` for `σ > 1`. -/
theorem reLD_eq_neg_logDeriv (σ : ℝ) (hσ : 1 < σ) :
    ReLD (σ : ℂ) = -((deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re) := by
  have h : 1 < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; exact hσ
  unfold ReLD
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (σ : ℂ)) h, neg_div, Complex.neg_re]

/-- **The pole bound, proved**: `Re(−ζ'/ζ)(σ) ≤ 1/(σ − 1) + A` for `1 < σ ≤ 2`. -/
theorem poleBound_exists : ∃ A : ℝ, PoleBound A := by
  obtain ⟨c, hc⟩ := log_deriv_riemannZeta_add_inv_sub_bounded.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc
  obtain ⟨δ, hδ, hball⟩ := hc
  have hm0 : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
  obtain ⟨σ0, hσ0def⟩ : ∃ σ0 : ℝ, σ0 = 1 + min (δ / 2) 1 := ⟨_, rfl⟩
  have hσ0 : 1 < σ0 := by rw [hσ0def]; linarith
  refine ⟨max c (ReLD (σ0 : ℂ)), fun σ hσ1 hσ2 => ?_⟩
  have hinv : 0 < 1 / (σ - 1) := one_div_pos.mpr (by linarith)
  by_cases hnear : σ < σ0
  · have hmin : min (δ / 2) 1 ≤ δ / 2 := min_le_left _ _
    have hs1 : (σ : ℂ) ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [Complex.ofReal_re, Complex.one_re] at h'
      linarith
    have hd : dist (σ : ℂ) 1 < δ := by
      have e : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by simp
      rw [Complex.dist_eq, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hb := hball hd (Set.mem_compl_singleton_iff.mpr hs1)
    simp only [norm_one, mul_one] at hb
    have hre := (Complex.abs_re_le_norm _).trans hb
    rw [Complex.add_re] at hre
    have hr : (((σ : ℂ) - 1)⁻¹).re = (σ - 1)⁻¹ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hr] at hre
    have hlo := (abs_le.mp hre).1
    rw [reLD_eq_neg_logDeriv σ hσ1, one_div]
    linarith [le_max_left c (ReLD (σ0 : ℂ))]
  · push_neg at hnear
    have h1 := reLD_antitone hσ0 hnear
    linarith [le_max_right c (ReLD (σ0 : ℂ))]

/-- **The region for `ζ` from two analytic inputs**: the shift bound and Landau's bound give
`Re ρ ≤ 1 − c / log |Im ρ|`; the pole bound is now proved. -/
theorem zeroFreeRegion_of_two_bounds {B D : ℝ} (hB : ShiftBound B) (hD : ZeroBound D) :
    ∃ c : ℝ, 0 < c ∧ ZeroFreeRegion c := by
  obtain ⟨A, hA⟩ := poleBound_exists
  exact zeroFreeRegion_of_bounds hA hB hD

variable {N : ℕ} [NeZero N]

/-- `Re F_χ(s)`, `F_χ(s) = Σ χ(n) Λ(n) n^{−s} = −L'/L(s, χ)` for `Re s > 1`. -/
noncomputable def ReLDchi (χ : DirichletCharacter ℂ N) (s : ℂ) : ℝ :=
  (LSeries (fun m : ℕ => χ m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) s).re

/-- Analytic input for `χ` (away from the real axis): `Re F_χ(σ + it) ≤ B log |t|`, `1 < σ ≤ 2`, `|t| ≥ 2`. -/
def ShiftBoundChi (χ : DirichletCharacter ℂ N) (B : ℝ) : Prop :=
  ∀ σ t : ℝ, 1 < σ → σ ≤ 2 → 2 ≤ |t| → ReLDchi χ ((σ : ℂ) + (t : ℂ) * Complex.I) ≤ B * Real.log |t|

/-- Analytic input for `χ` (Landau's bound at a zero `ρ = β + iγ` of `L(s, χ)`). -/
def ZeroBoundChi (χ : DirichletCharacter ℂ N) (D : ℝ) : Prop :=
  ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 2 ≤ |ρ.im| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    ReLDchi χ ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) ≤ D * Real.log |ρ.im| - 1 / (σ - ρ.re)

/-- The region for `L(s, χ)` with constant `c`. -/
def ZeroFreeRegionChi (χ : DirichletCharacter ℂ N) (c : ℝ) : Prop :=
  ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 2 ≤ |ρ.im| → ρ.re ≤ 1 - c / Real.log |ρ.im|

/-- Every zero of `L(s, χ)`, `χ ≠ 1`, has `Re ρ < 1` (Mathlib). -/
theorem re_lt_one_of_LFunction_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hz : DirichletCharacter.LFunction χ ρ = 0) : ρ.re < 1 := by
  by_contra h
  push_neg at h
  first
    | exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h hz
    | exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (Or.inl hχ) h hz

/-- The twisted 3-4-1 inequality in the form used by the region. -/
theorem three_four_one_ReLDchi (χ : DirichletCharacter ℂ N) (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * ReLD (σ : ℂ) + 4 * ReLDchi χ ((σ : ℂ) + (t : ℂ) * Complex.I)
      + ReLDchi (χ ^ 2) ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) :=
  three_four_one_twist χ σ t hσ

/-- **The de la Vallée Poussin region for `L(s, χ)`**: the pole bound of `ζ`, the shift bound for `χ²` and
Landau's bound for `χ` give `Re ρ ≤ 1 − c / log |Im ρ|` for every zero with `|Im ρ| ≥ 2`. -/
theorem zeroFreeRegionChi_of_bounds (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {A B D : ℝ}
    (hA : PoleBound A) (hB : ShiftBoundChi (χ ^ 2) B) (hD : ZeroBoundChi χ D) :
    ∃ c : ℝ, 0 < c ∧ ZeroFreeRegionChi χ c := by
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
  have hβ := re_lt_one_of_LFunction_zero χ hχ hz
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
  have h341 := three_four_one_ReLDchi χ σ γ hσ1
  have hP := hA σ hσ1 hσ2
  have hZ := hD ρ hz hγ σ hσ1 hσ2
  rw [← hγdef, ← hβdef, ← hLdef] at hZ
  have h2γ : 2 ≤ |2 * γ| := by
    rw [abs_mul, abs_two]
    linarith
  have hS := hB σ (2 * γ) hσ1 hσ2 h2γ
  have e2 : (σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I = (σ : ℂ) + 2 * (γ : ℂ) * Complex.I := by
    first | (push_cast; ring) | push_cast | simp
  rw [e2] at hS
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

/-- **The region for `L(s, χ)` from two analytic inputs** (the pole bound of `ζ` is proved). -/
theorem zeroFreeRegionChi_of_two_bounds (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {B D : ℝ}
    (hB : ShiftBoundChi (χ ^ 2) B) (hD : ZeroBoundChi χ D) : ∃ c : ℝ, 0 < c ∧ ZeroFreeRegionChi χ c := by
  obtain ⟨A, hA⟩ := poleBound_exists
  exact zeroFreeRegionChi_of_bounds χ hχ hA hB hD

end AST.LEFM.RH
