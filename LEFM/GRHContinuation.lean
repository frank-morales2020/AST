import AST.RHPartialSum
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# AST.LEFM — the reduction for Dirichlet L-functions (version 16)

For a Dirichlet character `χ ≠ 1`, `L(s, χ)` is entire and `-L'/L` is the L-series of `χ Λ` for `Re s > 1`.
With `c_χ(k) = χ(k) Λ(k)/√k` and `F_χ(n) = Σ_{k ≤ n} c_χ(k)` (no main term: `χ ≠ 1`):

  if `F_χ(n) = O_ε(n^ε)` for every `ε > 0` (`TwistFBoundEps χ`), then `L(s, χ) ≠ 0` for `Re s > 1/2` (`GRHRight χ`).

The proof is the V12 argument with `ζ` replaced by `L(·, χ)`: the Mellin transform of the partial sums
continues `-L'/L` to `Re s > 1/2`; on that convex half-plane `L' + G L` vanishes by the identity theorem;
at a zero of order `m ≥ 1`, `L'` has order `m − 1` but `−G L` order at least `m`. There is no pole, so one
convex region suffices. `GRHRight χ` is the half of GRH to the right of the critical line; for primitive `χ`
the functional equation gives the other half (not formalized here).
-/

namespace AST.LEFM.RH

open Filter Asymptotics MeasureTheory

variable {N : ℕ} [NeZero N]

/-- `χ(n) Λ(n)`, the coefficients of `-L'/L(s, χ)`. -/
noncomputable def chiLam (χ : DirichletCharacter ℂ N) : ℕ → ℂ :=
  fun n => χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-- `c_χ(k) = χ(k) Λ(k) / √k`. -/
noncomputable def coeffChi (χ : DirichletCharacter ℂ N) (k : ℕ) : ℂ :=
  chiLam χ k / ((Real.sqrt k : ℝ) : ℂ)

/-- `F_χ(n) = Σ_{k ≤ n} χ(k) Λ(k)/√k`. -/
noncomputable def sumChi (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, coeffChi χ k

/-- No zero of `L(s, χ)` to the right of the critical line. -/
def GRHRight (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0

/-- `F_χ(n) = O_ε(n^ε)` for every `ε > 0`. -/
def TwistFBoundEps (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖sumChi χ n‖ ≤ C * (n : ℝ) ^ ε

/-- The twisted block bound: `‖Σ_{a<n≤b} χ(n)Λ(n)/√n‖ = O_ε(b^ε)` on blocks `1 ≤ a < b ≤ 2a`. -/
def TwistBlockBoundEps (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 2 * a →
    ‖sumChi χ b - sumChi χ a‖ ≤ C * (b : ℝ) ^ ε

/-- `Re s > 1/2`. -/
def halfPlaneChi : Set ℂ := {s | 1 / 2 < s.re}

theorem isOpen_halfPlaneChi : IsOpen halfPlaneChi :=
  isOpen_lt continuous_const Complex.continuous_re

theorem convex_halfPlaneChi : Convex ℝ halfPlaneChi := by
  intro x hx y hy a b ha hb hab
  simp only [halfPlaneChi, Set.mem_setOf_eq] at hx hy ⊢
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  rw [e1]
  have := convex_comb_pos ha hb hab (by linarith : 0 < x.re - 1 / 2) (by linarith : 0 < y.re - 1 / 2)
  linarith

/-- `L(s, χ) ≠ 0` for `Re s > 1`. -/
theorem LFunction_ne_zero_right (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  first
    | exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
    | (rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
       exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs)

/-- The core: if `L' = -G L` for `Re s > 2` with `G` analytic on `Re s > 1/2`, then `L(·, χ)` has no zero there. -/
theorem LFunction_ne_zero_of_continuation (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G halfPlaneChi)
    (hGeq : ∀ s : ℂ, 2 < s.re →
      deriv (DirichletCharacter.LFunction χ) s = -G s * DirichletCharacter.LFunction χ s) :
    GRHRight χ := by
  have hUo : IsOpen halfPlaneChi := isOpen_halfPlaneChi
  have hUc : IsPreconnected halfPlaneChi := convex_halfPlaneChi.isPreconnected
  have hz₀U : (⟨3, 0⟩ : ℂ) ∈ halfPlaneChi := by
    show (1 : ℝ) / 2 < (⟨3, 0⟩ : ℂ).re
    norm_num
  have h3 : (2 : ℝ) < (⟨3, 0⟩ : ℂ).re := by norm_num
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) halfPlaneChi :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUo
  have hH : AnalyticOnNhd ℂ (fun s => deriv (DirichletCharacter.LFunction χ) s
      + G s * DirichletCharacter.LFunction χ s) halfPlaneChi :=
    hL.deriv.add (hG.mul hL)
  have hV : IsOpen (halfPlaneChi ∩ {s : ℂ | 2 < s.re}) :=
    hUo.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hev : (fun s => deriv (DirichletCharacter.LFunction χ) s
      + G s * DirichletCharacter.LFunction χ s) =ᶠ[nhds (⟨3, 0⟩ : ℂ)] 0 := by
    filter_upwards [hV.mem_nhds ⟨hz₀U, h3⟩] with s hs
    rw [Pi.zero_apply, hGeq s hs.2]
    ring
  have hHU := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀U hev
  intro ρ hρ hzero
  have hρU : ρ ∈ halfPlaneChi := hρ
  have hne : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hall := hL.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hρU htop
    exact LFunction_ne_zero_right χ hχ (by linarith : (1 : ℝ) < (⟨3, 0⟩ : ℂ).re) (hall hz₀U)
  have hd : analyticOrderAt (deriv (DirichletCharacter.LFunction χ)) ρ + 1
      = analyticOrderAt (DirichletCharacter.LFunction χ) ρ := by
    have h := (hL ρ hρU).analyticOrderAt_deriv_add_one
    rw [hzero] at h
    simpa using h
  have hderiv_eq : deriv (DirichletCharacter.LFunction χ) =ᶠ[nhds ρ]
      fun s => -G s * DirichletCharacter.LFunction χ s := by
    filter_upwards [hUo.mem_nhds hρU] with s hs
    have h0 := hHU hs
    simp only [Pi.zero_apply] at h0
    linear_combination h0
  have hmul : analyticOrderAt (fun s => -G s * DirichletCharacter.LFunction χ s) ρ
      = analyticOrderAt (fun s => -G s) ρ + analyticOrderAt (DirichletCharacter.LFunction χ) ρ :=
    analyticOrderAt_fun_mul (hG ρ hρU).neg (hL ρ hρU)
  have hle : analyticOrderAt (DirichletCharacter.LFunction χ) ρ + 1
      ≤ analyticOrderAt (DirichletCharacter.LFunction χ) ρ := by
    calc analyticOrderAt (DirichletCharacter.LFunction χ) ρ + 1
        ≤ analyticOrderAt (fun s => -G s) ρ + analyticOrderAt (DirichletCharacter.LFunction χ) ρ + 1 :=
          add_le_add le_add_self le_rfl
      _ = analyticOrderAt (deriv (DirichletCharacter.LFunction χ)) ρ + 1 := by
          rw [← hmul, analyticOrderAt_congr hderiv_eq]
      _ = analyticOrderAt (DirichletCharacter.LFunction χ) ρ := hd
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at hle
  have h2 : n + 1 ≤ n := by exact_mod_cast hle
  omega

/-- The twisted step function `A_χ(t) = Σ_{k ≤ ⌊t⌋} c_χ(k)`. -/
noncomputable def stepChi (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffChi χ k

theorem coeffChi_one (χ : DirichletCharacter ℂ N) : coeffChi χ 1 = 0 := by
  unfold coeffChi chiLam
  rw [ArithmeticFunction.vonMangoldt_apply_one]
  simp

theorem stepChi_zero_of_le_one (χ : DirichletCharacter ℂ N) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    stepChi χ x = 0 := by
  have hfl : ⌊x⌋₊ ≤ 1 := le_trans (Nat.floor_le_floor hx1) (by simp)
  unfold stepChi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfl with h | h
  · rw [h]
    simp
  · rw [h, Finset.Icc_self, Finset.sum_singleton, coeffChi_one]

theorem stepChi_isBigO_zero (χ : DirichletCharacter ℂ N) (b : ℝ) :
    stepChi χ =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (· ^ (-b)) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun x hx => ⟨hx.2, hx.1⟩⟩
  apply IsBigO.of_bound 0
  filter_upwards [hmem] with t ht
  rw [stepChi_zero_of_le_one χ t ht.1 ht.2.le]
  simp

theorem stepChi_locInt (χ : DirichletCharacter ℂ N) : LocallyIntegrableOn (stepChi χ) (Set.Ioi 0) := by
  show LocallyIntegrableOn (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffChi χ k) (Set.Ioi 0)
  have hg : LocallyIntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Ici 0) :=
    continuous_const.locallyIntegrable.locallyIntegrableOn _
  have h := locallyIntegrableOn_mul_sum_Icc (coeffChi χ) (m := 1) (le_refl (0 : ℝ)) hg
  have h2 := h.mono_set Set.Ioi_subset_Ici_self
  simpa only [one_mul] using h2

/-- `A_χ(t) = O(t^δ)` from `TwistFBoundEps`. -/
theorem stepChi_isBigO (χ : DirichletCharacter ℂ N) (hF : TwistFBoundEps χ) {δ : ℝ} (hδ : 0 < δ) :
    stepChi χ =O[atTop] fun t : ℝ => t ^ δ := by
  obtain ⟨C0, hC0⟩ := hF δ hδ
  apply IsBigO.of_bound (max C0 0)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hn1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hnt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hb : ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffChi χ k‖ ≤ C0 * (⌊t⌋₊ : ℝ) ^ δ := hC0 ⌊t⌋₊ hn1
  have hp : (⌊t⌋₊ : ℝ) ^ δ ≤ t ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hnt hδ.le
  have hp0 : 0 ≤ (⌊t⌋₊ : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnorm : ‖t ^ δ‖ = t ^ δ := Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)
  rw [hnorm]
  show ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffChi χ k‖ ≤ max C0 0 * t ^ δ
  have e1 : C0 * (⌊t⌋₊ : ℝ) ^ δ ≤ max C0 0 * (⌊t⌋₊ : ℝ) ^ δ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
  have e2 : max C0 0 * (⌊t⌋₊ : ℝ) ^ δ ≤ max C0 0 * t ^ δ :=
    mul_le_mul_of_nonneg_left hp (le_max_right _ _)
  linarith

theorem LSeriesSummable_coeffChi (χ : DirichletCharacter ℂ N) {w : ℂ} (hw : 1 / 2 < w.re) :
    LSeriesSummable (coeffChi χ) w := by
  have hs : 1 < (w + ((1 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  have h : LSeriesSummable (chiLam χ) (w + ((1 / 2 : ℝ) : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  exact (LSeriesSummable_shift (chiLam χ) w).mpr h

theorem LSeries_coeffChi (χ : DirichletCharacter ℂ N) (w : ℂ) :
    LSeries (coeffChi χ) w = LSeries (chiLam χ) (w + ((1 / 2 : ℝ) : ℂ)) :=
  LSeries_shift (chiLam χ) w

/-- The Mellin transform of the twisted step function. -/
noncomputable def mellinChi (χ : DirichletCharacter ℂ N) : ℂ → ℂ := mellin (stepChi χ)

/-- The continuation `G_χ(s) = (s − 1/2) M_χ(−(s − 1/2))` of `-L'/L(s, χ)`. -/
noncomputable def GChi (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (s - ((1 / 2 : ℝ) : ℂ)) * mellinChi χ (-(s - ((1 / 2 : ℝ) : ℂ)))

theorem mellinChi_eq_integral (χ : DirichletCharacter ℂ N) (w : ℂ) :
    mellinChi χ (-w) = ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffChi χ k) * (t : ℂ) ^ (-(w + 1)) := by
  unfold mellinChi mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi zero_le_one) ?_]
  · congr 1
    funext t
    rw [smul_eq_mul, mul_comm, show (-w - 1 : ℂ) = -(w + 1) by ring]
    try rfl
  · intro x hx
    simp only [Set.mem_diff, Set.mem_Ioi, not_lt] at hx
    rw [stepChi_zero_of_le_one χ x hx.1 hx.2, smul_zero]

/-- `G_χ = -L'/L(·, χ)` for `Re s > 2`. -/
theorem GChi_eq (χ : DirichletCharacter ℂ N) (hF : TwistFBoundEps χ) {s : ℂ} (hs : 2 < s.re) :
    GChi χ s = - deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  unfold GChi
  set w : ℂ := s - ((1 / 2 : ℝ) : ℂ) with hw
  have hwre : w.re = s.re - 1 / 2 := by
    rw [hw, Complex.sub_re, Complex.ofReal_re]
  have hsw : w + ((1 / 2 : ℝ) : ℂ) = s := by
    rw [hw]
    ring
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, coeffChi χ k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have h := (stepChi_isBigO χ hF one_pos).comp_tendsto tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, stepChi, Nat.floor_natCast] using h
  have hint := LSeries_eq_mul_integral (coeffChi χ) zero_le_one (by rw [hwre]; linarith)
    (LSeriesSummable_coeffChi χ (by rw [hwre]; linarith)) hO
  have hL : LSeries (coeffChi χ) w = w * mellinChi χ (-w) := by
    rw [hint, mellinChi_eq_integral]
  have hL2 := LSeries_coeffChi χ w
  rw [hsw] at hL2
  have hT : LSeries (chiLam χ) s
      = - deriv (LSeries (fun n : ℕ => χ n)) s / LSeries (fun n : ℕ => χ n) s :=
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ (by linarith)
  have hEq : LSeries (fun n : ℕ => χ n) =ᶠ[nhds s] DirichletCharacter.LFunction χ := by
    have hO : IsOpen {b : ℂ | (1 : ℝ) < b.re} := isOpen_lt continuous_const Complex.continuous_re
    have hsO : s ∈ {b : ℂ | (1 : ℝ) < b.re} := by
      simp only [Set.mem_setOf_eq]
      linarith
    filter_upwards [hO.mem_nhds hsO] with z hz
    exact (DirichletCharacter.LFunction_eq_LSeries χ hz).symm
  have hD : deriv (LSeries (fun n : ℕ => χ n)) s = deriv (DirichletCharacter.LFunction χ) s :=
    hEq.deriv_eq
  have hV : LSeries (fun n : ℕ => χ n) s = DirichletCharacter.LFunction χ s :=
    (DirichletCharacter.LFunction_eq_LSeries χ (by linarith)).symm
  rw [← hD, ← hV, ← hT, ← hL, hL2]

theorem GChi_analytic (χ : DirichletCharacter ℂ N) (hF : TwistFBoundEps χ) :
    AnalyticOnNhd ℂ (GChi χ) halfPlaneChi := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_halfPlaneChi
  intro s hs
  have hs1 : (1 : ℝ) / 2 < s.re := hs
  apply DifferentiableAt.differentiableWithinAt
  have hre : (-(s - ((1 / 2 : ℝ) : ℂ))).re = -(s.re - 1 / 2) := by
    rw [Complex.neg_re, Complex.sub_re, Complex.ofReal_re]
  have hδpos : 0 < (s.re - 1 / 2) / 2 := by linarith
  have hmel : DifferentiableAt ℂ (mellinChi χ) (-(s - ((1 / 2 : ℝ) : ℂ))) := by
    apply mellin_differentiableAt_of_isBigO_rpow (a := -((s.re - 1 / 2) / 2))
      (b := -(s.re - 1 / 2) - 1) (stepChi_locInt χ)
    · simpa only [neg_neg] using stepChi_isBigO χ hF hδpos
    · rw [hre]
      linarith
    · exact stepChi_isBigO_zero χ _
    · rw [hre]
      linarith
  have hinner : DifferentiableAt ℂ (fun z : ℂ => -(z - ((1 / 2 : ℝ) : ℂ))) s :=
    (differentiableAt_id.sub_const _).neg
  unfold GChi
  exact (differentiableAt_id.sub_const _).mul (hmel.comp s hinner)

/-- **The reduction for `L(s, χ)`.** If `F_χ(n) = O_ε(n^ε)` for every `ε > 0`, then `L(s, χ) ≠ 0` for `Re s > 1/2`. -/
theorem grhRight_of_twistFBoundEps (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hF : TwistFBoundEps χ) :
    GRHRight χ := by
  apply LFunction_ne_zero_of_continuation χ hχ (GChi_analytic χ hF)
  intro s hs
  have hz : DirichletCharacter.LFunction χ s ≠ 0 := LFunction_ne_zero_right χ hχ (by linarith)
  rw [GChi_eq χ hF hs]
  first
    | rw [neg_div, neg_neg, div_mul_cancel₀ _ hz]
    | field_simp

/-- Every twisted block deviation is a difference of two partial sums, so `TwistFBoundEps` gives the block form. -/
theorem twistBlockBoundEps_of_twistFBoundEps (χ : DirichletCharacter ℂ N) (h : TwistFBoundEps χ) :
    TwistBlockBoundEps χ := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨2 * max C 0, ?_⟩
  intro a b ha hab hb2
  have h1 := hC b (by omega)
  have h2 := hC a ha
  have hab' : (a : ℝ) ^ ε ≤ (b : ℝ) ^ ε :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hab.le) hε.le
  have hb0 : 0 ≤ (b : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha0 : 0 ≤ (a : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have e1 : C * (b : ℝ) ^ ε ≤ max C 0 * (b : ℝ) ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hb0
  have e2 : C * (a : ℝ) ^ ε ≤ max C 0 * (b : ℝ) ^ ε :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha0)
      (mul_le_mul_of_nonneg_left hab' (le_max_right _ _))
  have h3 := norm_sub_le (sumChi χ b) (sumChi χ a)
  linarith

end AST.LEFM.RH
