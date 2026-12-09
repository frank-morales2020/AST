import AST.GRHTransfer

/-!
# AST.LEFM — the exponent ladder (version 20)

V16–V19 proved, for every Dirichlet character `χ ≠ 1`, that `ψ(x, χ) = O(x^{1/2+ε})` gives GRH for `χ`.
This file proves the same reduction for **every exponent** `θ ∈ [0, 1]`:

  `ψ(x, χ) = O(x^{θ+ε})` for every `ε > 0`   ⟹   `L(s, χ) ≠ 0` for `Re s > θ`   (`zeroFreeRight_of_psiThetaBound`).

The proof is the V16 argument with `1/2` replaced by `θ`: the Mellin transform of the partial sums of
`χ(k)Λ(k)/k^θ` continues `−L'/L(·, χ)` to `Re s > θ`, and the identity theorem with the order of vanishing excludes
zeros there. The step `ψ ⟹ F` is complex summation by parts with `n^{−θ} − (n+1)^{−θ} ≤ n^{−θ}/(n+1)` for `θ ≤ 1`.

The ladder is non-empty and upward closed: `θ = 1` holds **unconditionally** (`psiThetaBound_one`, from
`Λ(k) ≤ log k`), and a bound at `θ` gives every `θ' ≥ θ` (`psiThetaBound_mono`). At `θ = 1/2` the hypothesis is
V16's `PsiChiBoundEps` (`psiThetaBound_half_iff`). The open problem is to move `θ` from `1` down to `1/2`.
-/

namespace AST.LEFM.RH

open Filter Asymptotics MeasureTheory

variable {N : ℕ} [NeZero N]

/-- `c_θ(k) = χ(k) Λ(k) / k^θ`. -/
noncomputable def coeffTh (χ : DirichletCharacter ℂ N) (θ : ℝ) (k : ℕ) : ℂ :=
  chiLam χ k / ((((k : ℝ) ^ θ) : ℝ) : ℂ)

/-- `F_{χ,θ}(n) = Σ_{k ≤ n} χ(k) Λ(k) / k^θ`. -/
noncomputable def sumTh (χ : DirichletCharacter ℂ N) (θ : ℝ) (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, coeffTh χ θ k

/-- `F_{χ,θ}(n) = O_ε(n^ε)` for every `ε > 0`. -/
def TwistThetaBound (χ : DirichletCharacter ℂ N) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖sumTh χ θ n‖ ≤ C * (n : ℝ) ^ ε

/-- `ψ(n, χ) = O_ε(n^{θ+ε})` for every `ε > 0`. -/
def PsiThetaBound (χ : DirichletCharacter ℂ N) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ (θ + ε)

/-- `L(s, χ) ≠ 0` for `Re s > θ`. -/
def ZeroFreeRight (χ : DirichletCharacter ℂ N) (θ : ℝ) : Prop :=
  ∀ s : ℂ, θ < s.re → DirichletCharacter.LFunction χ s ≠ 0

/-- `Re s > θ`. -/
def halfPlaneTh (θ : ℝ) : Set ℂ := {s | θ < s.re}

theorem isOpen_halfPlaneTh (θ : ℝ) : IsOpen (halfPlaneTh θ) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem convex_halfPlaneTh (θ : ℝ) : Convex ℝ (halfPlaneTh θ) := by
  intro x hx y hy a b ha hb hab
  simp only [halfPlaneTh, Set.mem_setOf_eq] at hx hy ⊢
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  rw [e1]
  have h := convex_comb_pos ha hb hab (by linarith : 0 < x.re - θ) (by linarith : 0 < y.re - θ)
  have e2 : θ = a * θ + b * θ := by rw [← add_mul, hab, one_mul]
  have e3 : a * (x.re - θ) + b * (y.re - θ) = a * x.re + b * y.re - (a * θ + b * θ) := by ring
  linarith

/-- The core, for any `θ ≤ 1`: if `L' = -G L` for `Re s > 2` with `G` analytic on `Re s > θ`, no zero there. -/
theorem LFunction_ne_zero_of_continuation_theta (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ}
    (hθ : θ ≤ 1) {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (halfPlaneTh θ))
    (hGeq : ∀ s : ℂ, 2 < s.re →
      deriv (DirichletCharacter.LFunction χ) s = -G s * DirichletCharacter.LFunction χ s) :
    ZeroFreeRight χ θ := by
  have hUo : IsOpen (halfPlaneTh θ) := isOpen_halfPlaneTh θ
  have hUc : IsPreconnected (halfPlaneTh θ) := (convex_halfPlaneTh θ).isPreconnected
  have hz₀U : (⟨3, 0⟩ : ℂ) ∈ halfPlaneTh θ := by
    show θ < (⟨3, 0⟩ : ℂ).re
    show θ < 3
    linarith
  have h3 : (2 : ℝ) < (⟨3, 0⟩ : ℂ).re := by norm_num
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (halfPlaneTh θ) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUo
  have hH : AnalyticOnNhd ℂ (fun s => deriv (DirichletCharacter.LFunction χ) s
      + G s * DirichletCharacter.LFunction χ s) (halfPlaneTh θ) :=
    hL.deriv.add (hG.mul hL)
  have hV : IsOpen (halfPlaneTh θ ∩ {s : ℂ | 2 < s.re}) :=
    hUo.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hev : (fun s => deriv (DirichletCharacter.LFunction χ) s
      + G s * DirichletCharacter.LFunction χ s) =ᶠ[nhds (⟨3, 0⟩ : ℂ)] 0 := by
    filter_upwards [hV.mem_nhds ⟨hz₀U, h3⟩] with s hs
    rw [Pi.zero_apply, hGeq s hs.2]
    ring
  have hHU := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀U hev
  intro ρ hρ hzero
  have hρU : ρ ∈ halfPlaneTh θ := hρ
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

/-- The step function `A_θ(t) = Σ_{k ≤ ⌊t⌋} c_θ(k)`. -/
noncomputable def stepTh (χ : DirichletCharacter ℂ N) (θ : ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffTh χ θ k

theorem coeffTh_one (χ : DirichletCharacter ℂ N) (θ : ℝ) : coeffTh χ θ 1 = 0 := by
  unfold coeffTh chiLam
  rw [ArithmeticFunction.vonMangoldt_apply_one]
  simp

theorem stepTh_zero_of_le_one (χ : DirichletCharacter ℂ N) (θ : ℝ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    stepTh χ θ x = 0 := by
  have hfl : ⌊x⌋₊ ≤ 1 := le_trans (Nat.floor_le_floor hx1) (by simp)
  unfold stepTh
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfl with h | h
  · rw [h]
    simp
  · rw [h, Finset.Icc_self, Finset.sum_singleton, coeffTh_one]

theorem stepTh_isBigO_zero (χ : DirichletCharacter ℂ N) (θ : ℝ) (b : ℝ) :
    stepTh χ θ =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (· ^ (-b)) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun x hx => ⟨hx.2, hx.1⟩⟩
  apply IsBigO.of_bound 0
  filter_upwards [hmem] with t ht
  rw [stepTh_zero_of_le_one χ θ t ht.1 ht.2.le]
  simp

theorem stepTh_locInt (χ : DirichletCharacter ℂ N) (θ : ℝ) : LocallyIntegrableOn (stepTh χ θ) (Set.Ioi 0) := by
  show LocallyIntegrableOn (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffTh χ θ k) (Set.Ioi 0)
  have hg : LocallyIntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Ici 0) :=
    continuous_const.locallyIntegrable.locallyIntegrableOn _
  have h := locallyIntegrableOn_mul_sum_Icc (coeffTh χ θ) (m := 1) (le_refl (0 : ℝ)) hg
  have h2 := h.mono_set Set.Ioi_subset_Ici_self
  simpa only [one_mul] using h2

theorem stepTh_isBigO (χ : DirichletCharacter ℂ N) {θ : ℝ} (hF : TwistThetaBound χ θ) {δ : ℝ} (hδ : 0 < δ) :
    stepTh χ θ =O[atTop] fun t : ℝ => t ^ δ := by
  obtain ⟨C0, hC0⟩ := hF δ hδ
  apply IsBigO.of_bound (max C0 0)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hn1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hnt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hb : ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffTh χ θ k‖ ≤ C0 * (⌊t⌋₊ : ℝ) ^ δ := hC0 ⌊t⌋₊ hn1
  have hp : (⌊t⌋₊ : ℝ) ^ δ ≤ t ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hnt hδ.le
  have hp0 : 0 ≤ (⌊t⌋₊ : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnorm : ‖t ^ δ‖ = t ^ δ := Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)
  rw [hnorm]
  show ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffTh χ θ k‖ ≤ max C0 0 * t ^ δ
  have e1 : C0 * (⌊t⌋₊ : ℝ) ^ δ ≤ max C0 0 * (⌊t⌋₊ : ℝ) ^ δ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
  have e2 : max C0 0 * (⌊t⌋₊ : ℝ) ^ δ ≤ max C0 0 * t ^ δ :=
    mul_le_mul_of_nonneg_left hp (le_max_right _ _)
  linarith

theorem rpow_cast (θ : ℝ) (n : ℕ) : ((((n : ℝ) ^ θ) : ℝ) : ℂ) = (n : ℂ) ^ ((θ : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- Dividing the coefficients by `k^θ` shifts the L-series by `θ`. -/
theorem termTh_shift (f : ℕ → ℂ) (θ : ℝ) (w : ℂ) (n : ℕ) :
    LSeries.term (fun k => f k / ((((k : ℝ) ^ θ) : ℝ) : ℂ)) w n = LSeries.term f (w + ((θ : ℝ) : ℂ)) n := by
  rcases eq_or_ne n 0 with h0 | hn
  · subst h0
    simp [LSeries.term]
  · rw [LSeries.term_def, LSeries.term_def, if_neg hn, if_neg hn]
    show f n / ((((n : ℝ) ^ θ) : ℝ) : ℂ) / (n : ℂ) ^ w = f n / (n : ℂ) ^ (w + ((θ : ℝ) : ℂ))
    rw [rpow_cast θ n, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
    ring

theorem LSeries_coeffTh (χ : DirichletCharacter ℂ N) (θ : ℝ) (w : ℂ) :
    LSeries (coeffTh χ θ) w = LSeries (chiLam χ) (w + ((θ : ℝ) : ℂ)) := by
  unfold LSeries
  rw [show LSeries.term (coeffTh χ θ) w = LSeries.term (chiLam χ) (w + ((θ : ℝ) : ℂ))
    from funext (termTh_shift (chiLam χ) θ w)]

theorem LSeriesSummable_coeffTh (χ : DirichletCharacter ℂ N) (θ : ℝ) {w : ℂ} (hw : 1 < w.re + θ) :
    LSeriesSummable (coeffTh χ θ) w := by
  have hs : 1 < (w + ((θ : ℝ) : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    exact hw
  have h : LSeriesSummable (chiLam χ) (w + ((θ : ℝ) : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  unfold LSeriesSummable
  rw [show LSeries.term (coeffTh χ θ) w = LSeries.term (chiLam χ) (w + ((θ : ℝ) : ℂ))
    from funext (termTh_shift (chiLam χ) θ w)]
  exact h

/-- The Mellin transform of the step function. -/
noncomputable def mellinTh (χ : DirichletCharacter ℂ N) (θ : ℝ) : ℂ → ℂ := mellin (stepTh χ θ)

/-- The continuation `G_θ(s) = (s − θ) M_θ(−(s − θ))` of `-L'/L(s, χ)`. -/
noncomputable def GTh (χ : DirichletCharacter ℂ N) (θ : ℝ) (s : ℂ) : ℂ :=
  (s - ((θ : ℝ) : ℂ)) * mellinTh χ θ (-(s - ((θ : ℝ) : ℂ)))

theorem mellinTh_eq_integral (χ : DirichletCharacter ℂ N) (θ : ℝ) (w : ℂ) :
    mellinTh χ θ (-w) = ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeffTh χ θ k) * (t : ℂ) ^ (-(w + 1)) := by
  unfold mellinTh mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi zero_le_one) ?_]
  · congr 1
    funext t
    rw [smul_eq_mul, mul_comm, show (-w - 1 : ℂ) = -(w + 1) by ring]
    try rfl
  · intro x hx
    simp only [Set.mem_diff, Set.mem_Ioi, not_lt] at hx
    rw [stepTh_zero_of_le_one χ θ x hx.1 hx.2, smul_zero]

/-- `G_θ = -L'/L(·, χ)` for `Re s > 2`, when `θ ≤ 1`. -/
theorem GTh_eq (χ : DirichletCharacter ℂ N) {θ : ℝ} (hθ : θ ≤ 1) (hF : TwistThetaBound χ θ) {s : ℂ}
    (hs : 2 < s.re) :
    GTh χ θ s = - deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  unfold GTh
  set w : ℂ := s - ((θ : ℝ) : ℂ) with hw
  have hwre : w.re = s.re - θ := by
    rw [hw, Complex.sub_re, Complex.ofReal_re]
  have hsw : w + ((θ : ℝ) : ℂ) = s := by
    rw [hw]
    ring
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, coeffTh χ θ k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have h := (stepTh_isBigO χ hF one_pos).comp_tendsto tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, stepTh, Nat.floor_natCast] using h
  have hint := LSeries_eq_mul_integral (coeffTh χ θ) zero_le_one (by rw [hwre]; linarith)
    (LSeriesSummable_coeffTh χ θ (by rw [hwre]; linarith)) hO
  have hL : LSeries (coeffTh χ θ) w = w * mellinTh χ θ (-w) := by
    rw [hint, mellinTh_eq_integral]
  have hL2 := LSeries_coeffTh χ θ w
  rw [hsw] at hL2
  have hT : LSeries (chiLam χ) s
      = - deriv (LSeries (fun n : ℕ => χ n)) s / LSeries (fun n : ℕ => χ n) s :=
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ (by linarith)
  have hEq : LSeries (fun n : ℕ => χ n) =ᶠ[nhds s] DirichletCharacter.LFunction χ := by
    have hO' : IsOpen {b : ℂ | (1 : ℝ) < b.re} := isOpen_lt continuous_const Complex.continuous_re
    have hsO : s ∈ {b : ℂ | (1 : ℝ) < b.re} := by
      simp only [Set.mem_setOf_eq]
      linarith
    filter_upwards [hO'.mem_nhds hsO] with z hz
    exact (DirichletCharacter.LFunction_eq_LSeries χ hz).symm
  have hD : deriv (LSeries (fun n : ℕ => χ n)) s = deriv (DirichletCharacter.LFunction χ) s :=
    hEq.deriv_eq
  have hV : LSeries (fun n : ℕ => χ n) s = DirichletCharacter.LFunction χ s :=
    (DirichletCharacter.LFunction_eq_LSeries χ (by linarith)).symm
  rw [← hD, ← hV, ← hT, ← hL, hL2]

theorem GTh_analytic (χ : DirichletCharacter ℂ N) {θ : ℝ} (hF : TwistThetaBound χ θ) :
    AnalyticOnNhd ℂ (GTh χ θ) (halfPlaneTh θ) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_halfPlaneTh θ)
  intro s hs
  have hs1 : θ < s.re := hs
  apply DifferentiableAt.differentiableWithinAt
  have hre : (-(s - ((θ : ℝ) : ℂ))).re = -(s.re - θ) := by
    rw [Complex.neg_re, Complex.sub_re, Complex.ofReal_re]
  have hδpos : 0 < (s.re - θ) / 2 := by linarith
  have hmel : DifferentiableAt ℂ (mellinTh χ θ) (-(s - ((θ : ℝ) : ℂ))) := by
    apply mellin_differentiableAt_of_isBigO_rpow (a := -((s.re - θ) / 2))
      (b := -(s.re - θ) - 1) (stepTh_locInt χ θ)
    · simpa only [neg_neg] using stepTh_isBigO χ hF hδpos
    · rw [hre]
      linarith
    · exact stepTh_isBigO_zero χ θ _
    · rw [hre]
      linarith
  have hinner : DifferentiableAt ℂ (fun z : ℂ => -(z - ((θ : ℝ) : ℂ))) s :=
    (differentiableAt_id.sub_const _).neg
  unfold GTh
  exact (differentiableAt_id.sub_const _).mul (hmel.comp s hinner)

/-- **The reduction at exponent `θ ≤ 1`.** If `F_{χ,θ}(n) = O(n^ε)` for every `ε`, then `L(s, χ) ≠ 0` for `Re s > θ`. -/
theorem zeroFreeRight_of_twistThetaBound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ} (hθ : θ ≤ 1)
    (hF : TwistThetaBound χ θ) : ZeroFreeRight χ θ := by
  apply LFunction_ne_zero_of_continuation_theta χ hχ hθ (GTh_analytic χ hF)
  intro s hs
  have hz : DirichletCharacter.LFunction χ s ≠ 0 := LFunction_ne_zero_right χ hχ (by linarith)
  rw [GTh_eq χ hθ hF hs]
  first
    | rw [neg_div, neg_neg, div_mul_cancel₀ _ hz]
    | field_simp

theorem sumTh_succ (χ : DirichletCharacter ℂ N) (θ : ℝ) (n : ℕ) :
    sumTh χ θ (n + 1) = sumTh χ θ n + chiLam χ (n + 1) / (((((n : ℝ) + 1) ^ θ) : ℝ) : ℂ) := by
  unfold sumTh coeffTh
  rw [Finset.sum_Icc_succ_top (by omega)]
  first
    | (push_cast; ring)
    | push_cast
    | simp only [Nat.cast_succ]
    | simp [Nat.cast_add]

/-- One step of summation by parts at exponent `θ`. -/
theorem TTh_succ (χ : DirichletCharacter ℂ N) (θ : ℝ) (n : ℕ) :
    sumTh χ θ (n + 1) - psiChi χ (n + 1) / (((((n + 1 : ℕ) : ℝ) ^ θ) : ℝ) : ℂ)
      = (sumTh χ θ n - psiChi χ n / ((((n : ℝ) ^ θ) : ℝ) : ℂ))
        + psiChi χ n * (((1 / (n : ℝ) ^ θ - 1 / ((n : ℝ) + 1) ^ θ : ℝ)) : ℂ) := by
  rw [sumTh_succ, psiChi_succ]
  first
    | (push_cast; ring)
    | (simp only [Nat.cast_succ, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]; ring)

/-- `n^{−θ} − (n+1)^{−θ} ≤ 1/(n^θ (n+1))` for `0 ≤ θ ≤ 1`, and it is `≥ 0`. -/
theorem inv_rpow_step (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ 1 / (n : ℝ) ^ θ - 1 / ((n : ℝ) + 1) ^ θ ∧
      1 / (n : ℝ) ^ θ - 1 / ((n : ℝ) + 1) ^ θ ≤ 1 / ((n : ℝ) ^ θ * ((n : ℝ) + 1)) := by
  have hx0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have ha : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hx0 θ
  have hb : 0 < ((n : ℝ) + 1) ^ θ := Real.rpow_pos_of_pos hx1 θ
  have hab : (n : ℝ) ^ θ ≤ ((n : ℝ) + 1) ^ θ := Real.rpow_le_rpow hx0.le (by linarith) hθ0
  refine ⟨?_, ?_⟩
  · have h := one_div_le_one_div_of_le ha hab
    linarith
  · have hr0 : 0 < (n : ℝ) / ((n : ℝ) + 1) := div_pos hx0 hx1
    have hr1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hx1]
      linarith
    have hrat : (n : ℝ) / ((n : ℝ) + 1) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ θ := by
      have h := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hθ1
      rwa [Real.rpow_one] at h
    rw [Real.div_rpow hx0.le hx1.le θ, div_le_div_iff₀ hx1 hb] at hrat
    rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (mul_pos ha hb) (mul_pos ha hx1)]
    nlinarith [mul_le_mul_of_nonneg_left hrat ha.le]

/-- One summation-by-parts term at exponent `θ`. -/
theorem stepTh_term_le {C ε θ : ℝ} (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) (hn : 1 ≤ n) {P : ℂ}
    (hP : ‖P‖ ≤ C * (n : ℝ) ^ (θ + ε)) :
    ‖P * (((1 / (n : ℝ) ^ θ - 1 / ((n : ℝ) + 1) ^ θ : ℝ)) : ℂ)‖ ≤ C * (n : ℝ) ^ ε * (1 / ((n : ℝ) + 1)) := by
  have hx0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have ha : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hx0 θ
  obtain ⟨hd0, hd⟩ := inv_rpow_step θ hθ0 hθ1 n hn
  have hpe : (n : ℝ) ^ (θ + ε) = (n : ℝ) ^ θ * (n : ℝ) ^ ε := Real.rpow_add hx0 θ ε
  have hCx : 0 ≤ C * (n : ℝ) ^ (θ + ε) := mul_nonneg hC (Real.rpow_nonneg hx0.le _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd0]
  calc ‖P‖ * (1 / (n : ℝ) ^ θ - 1 / ((n : ℝ) + 1) ^ θ)
      ≤ C * (n : ℝ) ^ (θ + ε) * (1 / ((n : ℝ) ^ θ * ((n : ℝ) + 1))) :=
        mul_le_mul hP hd hd0 hCx
    _ = C * (n : ℝ) ^ ε * (1 / ((n : ℝ) + 1)) := by
        rw [hpe]
        have ha' : (n : ℝ) ^ θ ≠ 0 := ha.ne'
        have hx1' : (n : ℝ) + 1 ≠ 0 := hx1.ne'
        first
          | (field_simp; ring)
          | field_simp
          | (rw [one_div_mul_one_div_rev, mul_comm (1 / ((n : ℝ) + 1)) (1 / (n : ℝ) ^ θ)]
             field_simp)

/-- Summation by parts as an induction: `‖T(n)‖ ≤ ‖T(1)‖ + C n^ε log n`. -/
theorem TTh_bound (χ : DirichletCharacter ℂ N) {θ C ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hP : ∀ n : ℕ, 1 ≤ n → ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ (θ + ε)) (n : ℕ) (hn : 1 ≤ n) :
    ‖sumTh χ θ n - psiChi χ n / ((((n : ℝ) ^ θ) : ℝ) : ℂ)‖
      ≤ ‖sumTh χ θ 1 - psiChi χ 1 / (((((1 : ℕ) : ℝ) ^ θ) : ℝ) : ℂ)‖ + C * (n : ℝ) ^ ε * Real.log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    first
      | simp
      | norm_num
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hstep := stepTh_term_le hC hθ0 hθ1 n hn (hP n hn)
    have hlog := log_succ_ge n hn
    have hpow : (n : ℝ) ^ ε ≤ ((n : ℝ) + 1) ^ ε := Real.rpow_le_rpow hn0.le (by linarith) hε
    have hpow0 : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg hn0.le _
    have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    rw [TTh_succ χ θ n, hcast]
    calc ‖(sumTh χ θ n - psiChi χ n / ((((n : ℝ) ^ θ) : ℝ) : ℂ))
            + psiChi χ n * (((1 / (n : ℝ) ^ θ - 1 / ((n : ℝ) + 1) ^ θ : ℝ)) : ℂ)‖
        ≤ ‖sumTh χ θ n - psiChi χ n / ((((n : ℝ) ^ θ) : ℝ) : ℂ)‖
            + ‖psiChi χ n * (((1 / (n : ℝ) ^ θ - 1 / ((n : ℝ) + 1) ^ θ : ℝ)) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (‖sumTh χ θ 1 - psiChi χ 1 / (((((1 : ℕ) : ℝ) ^ θ) : ℝ) : ℂ)‖ + C * (n : ℝ) ^ ε * Real.log n)
            + C * (n : ℝ) ^ ε * (1 / ((n : ℝ) + 1)) := add_le_add ih hstep
      _ = ‖sumTh χ θ 1 - psiChi χ 1 / (((((1 : ℕ) : ℝ) ^ θ) : ℝ) : ℂ)‖
            + C * (n : ℝ) ^ ε * (Real.log n + 1 / ((n : ℝ) + 1)) := by ring
      _ ≤ ‖sumTh χ θ 1 - psiChi χ 1 / (((((1 : ℕ) : ℝ) ^ θ) : ℝ) : ℂ)‖
            + C * (n : ℝ) ^ ε * Real.log ((n : ℝ) + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (mul_nonneg hC hpow0))
      _ ≤ ‖sumTh χ θ 1 - psiChi χ 1 / (((((1 : ℕ) : ℝ) ^ θ) : ℝ) : ℂ)‖
            + C * ((n : ℝ) + 1) ^ ε * Real.log ((n : ℝ) + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hlog1)

/-- `ψ(n, χ) = O(n^{θ+ε})` gives `F_{χ,θ}(n) = O(n^ε)`, for `0 ≤ θ ≤ 1`. -/
theorem twistThetaBound_of_psiThetaBound (χ : DirichletCharacter ℂ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hP : PsiThetaBound χ θ) : TwistThetaBound χ θ := by
  intro ε hε
  obtain ⟨C0, hC0⟩ := hP (ε / 2) (by linarith)
  obtain ⟨C, hC, hPC⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ (θ + ε / 2) :=
    ⟨max C0 0, le_max_right _ _, fun n hn => le_trans (hC0 n hn)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  set K := ‖sumTh χ θ 1 - psiChi χ 1 / (((((1 : ℕ) : ℝ) ^ θ) : ℝ) : ℂ)‖ with hK
  refine ⟨K + C * (2 / ε) + C, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hn0 θ
  have hT := TTh_bound χ hθ0 hθ1 hC (by linarith : (0 : ℝ) ≤ ε / 2) hPC n hn
  have hpow : (n : ℝ) ^ (θ + ε / 2) = (n : ℝ) ^ θ * (n : ℝ) ^ (ε / 2) := Real.rpow_add hn0 θ (ε / 2)
  have hdiv : ‖psiChi χ n / ((((n : ℝ) ^ θ) : ℝ) : ℂ)‖ ≤ C * (n : ℝ) ^ (ε / 2) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_le_iff₀ ha]
    calc ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ (θ + ε / 2) := hPC n hn
      _ = C * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ θ := by rw [hpow]; ring
  have hS : ‖sumTh χ θ n‖ ≤ ‖sumTh χ θ n - psiChi χ n / ((((n : ℝ) ^ θ) : ℝ) : ℂ)‖
      + ‖psiChi χ n / ((((n : ℝ) ^ θ) : ℝ) : ℂ)‖ := by
    have h := norm_add_le (sumTh χ θ n - psiChi χ n / ((((n : ℝ) ^ θ) : ℝ) : ℂ))
      (psiChi χ n / ((((n : ℝ) ^ θ) : ℝ) : ℂ))
    rwa [sub_add_cancel] at h
  have hq0 : 0 ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_nonneg hn0.le _
  have hlog : Real.log n ≤ (n : ℝ) ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hn0.le (by linarith)
  have hsq : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have e1 : (n : ℝ) ^ (ε / 2) / (ε / 2) = 2 / ε * (n : ℝ) ^ (ε / 2) := by ring
  have a3 : C * (n : ℝ) ^ (ε / 2) * Real.log n ≤ C * (2 / ε) * (n : ℝ) ^ ε := by
    have h1 : (n : ℝ) ^ (ε / 2) * Real.log n ≤ (n : ℝ) ^ (ε / 2) * (2 / ε * (n : ℝ) ^ (ε / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hq0
      linarith
    have h2 : (n : ℝ) ^ (ε / 2) * (2 / ε * (n : ℝ) ^ (ε / 2)) = 2 / ε * (n : ℝ) ^ ε := by
      rw [← hsq]
      ring
    calc C * (n : ℝ) ^ (ε / 2) * Real.log n = C * ((n : ℝ) ^ (ε / 2) * Real.log n) := by ring
      _ ≤ C * ((n : ℝ) ^ (ε / 2) * (2 / ε * (n : ℝ) ^ (ε / 2))) := mul_le_mul_of_nonneg_left h1 hC
      _ = C * (2 / ε) * (n : ℝ) ^ ε := by rw [h2]; ring
  have hpe : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  have a4 : C * (n : ℝ) ^ (ε / 2) ≤ C * (n : ℝ) ^ ε :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hC
  have a1 : K ≤ K * (n : ℝ) ^ ε := le_mul_of_one_le_right (norm_nonneg _) hpe
  have goal_rhs : (K + C * (2 / ε) + C) * (n : ℝ) ^ ε
      = K * (n : ℝ) ^ ε + C * (2 / ε) * (n : ℝ) ^ ε + C * (n : ℝ) ^ ε := by ring
  rw [goal_rhs]
  linarith

/-- **The exponent ladder**: for `0 ≤ θ ≤ 1`, `ψ(x, χ) = O(x^{θ+ε})` for every `ε > 0` gives `L(s, χ) ≠ 0` for
`Re s > θ`. -/
theorem zeroFreeRight_of_psiThetaBound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hP : PsiThetaBound χ θ) : ZeroFreeRight χ θ :=
  zeroFreeRight_of_twistThetaBound χ hχ hθ1 (twistThetaBound_of_psiThetaBound χ hθ0 hθ1 hP)

/-- The ladder is upward closed. -/
theorem psiThetaBound_mono (χ : DirichletCharacter ℂ N) {θ θ' : ℝ} (h : θ ≤ θ') (hP : PsiThetaBound χ θ) :
    PsiThetaBound χ θ' := by
  intro ε hε
  obtain ⟨C, hC⟩ := hP ε hε
  refine ⟨max C 0, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (θ + ε) ≤ (n : ℝ) ^ (θ' + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hp0 : 0 ≤ (n : ℝ) ^ (θ + ε) := Real.rpow_nonneg (by linarith) _
  calc ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ (θ + ε) := hC n hn
    _ ≤ max C 0 * (n : ℝ) ^ (θ + ε) := mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
    _ ≤ max C 0 * (n : ℝ) ^ (θ' + ε) := mul_le_mul_of_nonneg_left hp (le_max_right _ _)

/-- `‖ψ(n, χ)‖ ≤ n log n`, since `|χ(k)| ≤ 1` and `Λ(k) ≤ log k ≤ log n`. -/
theorem norm_psiChi_le (χ : DirichletCharacter ℂ N) (n : ℕ) : ‖psiChi χ n‖ ≤ n * Real.log n := by
  unfold psiChi
  calc ‖∑ k ∈ Finset.Icc 1 n, chiLam χ k‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖chiLam χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log n := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.2
        unfold chiLam
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
        calc ‖χ (k : ZMod N)‖ * ArithmeticFunction.vonMangoldt k ≤ 1 * ArithmeticFunction.vonMangoldt k :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) hΛ0
          _ = ArithmeticFunction.vonMangoldt k := one_mul _
          _ ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log n := Real.log_le_log hk0 hkn
    _ = n * Real.log n := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        first
          | simp
          | (rw [Nat.add_sub_cancel])

/-- **The bottom rung, unconditionally**: `ψ(x, χ) = O(x^{1+ε})` for every `ε > 0`. -/
theorem psiThetaBound_one (χ : DirichletCharacter ℂ N) : PsiThetaBound χ 1 := by
  intro ε hε
  refine ⟨1 / ε, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : Real.log n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn0.le hε
  have hpow : (n : ℝ) ^ ((1 : ℝ) + ε) = n * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  calc ‖psiChi χ n‖ ≤ n * Real.log n := norm_psiChi_le χ n
    _ ≤ n * ((n : ℝ) ^ ε / ε) := mul_le_mul_of_nonneg_left hlog hn0.le
    _ = 1 / ε * (n : ℝ) ^ ((1 : ℝ) + ε) := by rw [hpow]; ring

/-- The chain runs unconditionally at `θ = 1`: `L(s, χ) ≠ 0` for `Re s > 1`, through the ladder. -/
theorem zeroFreeRight_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : ZeroFreeRight χ 1 :=
  zeroFreeRight_of_psiThetaBound χ hχ zero_le_one le_rfl (psiThetaBound_one χ)

/-- At `θ = 1/2` the ladder hypothesis is V16's `PsiChiBoundEps`. -/
theorem psiThetaBound_half_iff (χ : DirichletCharacter ℂ N) : PsiThetaBound χ (1 / 2) ↔ PsiChiBoundEps χ := by
  first
    | exact Iff.rfl
    | (unfold PsiThetaBound PsiChiBoundEps; norm_num)

/-- At `θ = 1/2` the ladder is GRH: the rung `1/2` gives every zero with `Re s > 0` on the line. -/
theorem grhChi_of_psiThetaBound_half (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hP : PsiThetaBound χ (1 / 2)) :
    GRHChi χ :=
  grhChi_of_psiChiBoundEps_any χ hχ ((psiThetaBound_half_iff χ).mp hP)

end AST.LEFM.RH

/-!
# AST.LEFM — the strip and the ladder exponent (version 21)

V20 proved the exponent ladder: `ψ(x, χ) = O(x^{θ+ε})` gives `L(s, χ) ≠ 0` for `Re s > θ`. This file adds the other
side of the critical strip and turns the ladder into one number per character.

* **Closed boundary.** `L(s, χ) ≠ 0` for `Re s ≥ 1` (Mathlib), so every zero with `Re s > 0` lies in `0 < Re s < 1`.
* **Strip theorem.** For every `χ ≠ 1`, primitive or not, the rung `θ` puts every zero with `Re s > 0` in the strip
  `1 − θ ≤ Re s ≤ θ` (`strip_of_psiThetaBound_any`): the right edge from the ladder, the left edge from the functional
  equation through `χ⁻¹`, whose `ψ` is the conjugate of `ψ(x, χ)`. At `θ = 1/2` the strip is the line: GRH.
* **Transfer at every rung.** `ψ(x, χ)` and `ψ(x, χ*)` differ by `O(log² x)`, so the two satisfy the same rungs.
* **The ladder exponent** `Θ(χ) = inf {θ ∈ [0, 1] : ψ(x, χ) = O(x^{θ+ε})}`. Unconditionally `0 ≤ Θ(χ) ≤ 1`;
  `L(s, χ) ≠ 0` for `Re s > Θ(χ)`; every zero with `Re s > 0` has `1 − Θ(χ) ≤ Re s ≤ Θ(χ)`; `Θ(χ⁻¹) = Θ(χ)` and
  `Θ(χ*) = Θ(χ)`. In the converse direction, a single zero with `Re s > 0` forces `Θ(χ) ≥ 1/2`: no bound on
  `ψ(x, χ)` can be better than `x^{1/2}`. GRH follows from `Θ(χ) ≤ 1/2`, and with a zero, the twisted bound at `1/2`
  pins `Θ(χ) = 1/2` exactly.
-/

namespace AST.LEFM.RH

variable {N : ℕ} [NeZero N]

/-- `L(s, χ) ≠ 0` for `Re s ≥ θ`. -/
def ZeroFreeClosed (χ : DirichletCharacter ℂ N) (θ : ℝ) : Prop :=
  ∀ s : ℂ, θ ≤ s.re → DirichletCharacter.LFunction χ s ≠ 0

/-- **The closed boundary**: `L(s, χ) ≠ 0` for `Re s ≥ 1` (Mathlib's nonvanishing on `Re s = 1`). -/
theorem zeroFreeClosed_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : ZeroFreeClosed χ 1 := by
  intro s hs
  first
    | exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs
    | exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs

/-- The closed rung contains the open one. -/
theorem zeroFreeRight_of_zeroFreeClosed (χ : DirichletCharacter ℂ N) {θ : ℝ} (h : ZeroFreeClosed χ θ) :
    ZeroFreeRight χ θ :=
  fun s hs => h s hs.le

/-- Every zero lies left of `Re s = 1`. -/
theorem re_lt_one_of_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hz : DirichletCharacter.LFunction χ s = 0) : s.re < 1 := by
  by_contra h
  push_neg at h
  exact zeroFreeClosed_one χ hχ s h hz

/-- **The critical strip**, unconditionally: every zero of `L(s, χ)` with `Re s > 0` has `0 < Re s < 1`. -/
theorem critical_strip (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) : 0 < s.re ∧ s.re < 1 :=
  ⟨hs, re_lt_one_of_zero χ hχ hz⟩

/-- The rung `θ` for `χ` gives the rung `θ` for `χ⁻¹`, since `ψ(n, χ⁻¹)` is the conjugate of `ψ(n, χ)`. -/
theorem psiThetaBound_inv (χ : DirichletCharacter ℂ N) {θ : ℝ} (h : PsiThetaBound χ θ) : PsiThetaBound χ⁻¹ θ := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, fun n hn => by rw [psiChi_inv, Complex.norm_conj]; exact hC n hn⟩

theorem psiThetaBound_inv_iff (χ : DirichletCharacter ℂ N) {θ : ℝ} : PsiThetaBound χ⁻¹ θ ↔ PsiThetaBound χ θ := by
  constructor
  · intro h
    have h2 := psiThetaBound_inv χ⁻¹ h
    rwa [inv_inv] at h2
  · exact psiThetaBound_inv χ

/-- A zero of a primitive `L(s, χ)` with `Re s > 0` reflects to a zero of `L(1 − s, χ⁻¹)`. -/
theorem zero_reflect {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (h1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) : DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0 := by
  have hs1 : s ≠ 1 := by
    intro h
    have hr : s.re < 1 := re_lt_one_of_zero χ h1 hz
    rw [h, Complex.one_re] at hr
    exact lt_irrefl _ hr
  exact LFunction_inv_one_sub_eq_zero hχ hs hs1 hz

/-- **The strip theorem** for a primitive character: zero-free right of `θ` for `χ` and for `χ⁻¹` puts every zero
with `Re s > 0` in `1 − θ ≤ Re s ≤ θ`. -/
theorem strip_of_zeroFreeRight {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (h1 : χ ≠ 1) {θ : ℝ}
    (hR : ZeroFreeRight χ θ) (hRi : ZeroFreeRight χ⁻¹ θ) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) : 1 - θ ≤ s.re ∧ s.re ≤ θ := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have h' := zero_reflect hχ h1 hs hz
    have hre : θ < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    exact hRi (1 - s) hre h'
  · by_contra hlt
    push_neg at hlt
    exact hR s hlt hz

/-- The strip theorem from the rung `θ` of the ladder, primitive `χ`. -/
theorem strip_of_psiThetaBound {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (h1 : χ ≠ 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hP : PsiThetaBound χ θ) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) : 1 - θ ≤ s.re ∧ s.re ≤ θ :=
  strip_of_zeroFreeRight hχ h1 (zeroFreeRight_of_psiThetaBound χ h1 hθ0 hθ1 hP)
    (zeroFreeRight_of_psiThetaBound χ⁻¹ (inv_ne_one.mpr h1) hθ0 hθ1 (psiThetaBound_inv χ hP)) hs hz

/-- `⌊log₂ n⌋ ≤ n^{θ+ε} / (ε log 2)` for `θ ≥ 0`, `ε > 0`, `n ≥ 1`. -/
theorem natLog_le_rpow {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 1 / (ε * Real.log 2) * (n : ℝ) ^ (θ + ε) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have h := Real.natLog_le_logb n 2
    simpa [Real.logb] using h
  have hkl : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := (le_div_iff₀ hl2).mp hk
  have hlog : Real.log n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn0 hε
  have hpow : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (θ + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hεl : 0 < ε * Real.log 2 := mul_pos hε hl2
  have h1 : (Nat.log 2 n : ℝ) * Real.log 2 * ε ≤ (n : ℝ) ^ ε / ε * ε :=
    mul_le_mul_of_nonneg_right (le_trans hkl hlog) hε.le
  have h2 : (n : ℝ) ^ ε / ε * ε = (n : ℝ) ^ ε := div_mul_cancel₀ _ hε.ne'
  have h3 : (Nat.log 2 n : ℝ) * (ε * Real.log 2) = (Nat.log 2 n : ℝ) * Real.log 2 * ε := by ring
  have hL0 : (Nat.log 2 n : ℝ) * (ε * Real.log 2) ≤ (n : ℝ) ^ (θ + ε) := by
    rw [h3]
    linarith
  have e : 1 / (ε * Real.log 2) * (n : ℝ) ^ (θ + ε) = (n : ℝ) ^ (θ + ε) / (ε * Real.log 2) := by ring
  rw [e, le_div_iff₀ hεl]
  exact hL0

/-- `‖ψ(n, χ*) − ψ(n, χ)‖ ≤ (log N / (ε log 2)) n^{θ+ε}` for `θ ≥ 0`, `ε > 0`, `n ≥ 1`. -/
theorem psiChi_primitive_sub_le_rpow (χ : DirichletCharacter ℂ N) {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖psiChi χ.primitiveCharacter n - psiChi χ n‖
      ≤ 1 / (ε * Real.log 2) * Real.log N * (n : ℝ) ^ (θ + ε) := by
  have hlN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hL := natLog_le_rpow hθ hε n hn
  have hLN : (Nat.log 2 n : ℝ) * Real.log N ≤ 1 / (ε * Real.log 2) * (n : ℝ) ^ (θ + ε) * Real.log N :=
    mul_le_mul_of_nonneg_right hL hlN
  have e : 1 / (ε * Real.log 2) * (n : ℝ) ^ (θ + ε) * Real.log N
      = 1 / (ε * Real.log 2) * Real.log N * (n : ℝ) ^ (θ + ε) := by ring
  calc ‖psiChi χ.primitiveCharacter n - psiChi χ n‖ ≤ (Nat.log 2 n : ℝ) * Real.log N := psiChi_primitive_sub χ n
    _ ≤ 1 / (ε * Real.log 2) * (n : ℝ) ^ (θ + ε) * Real.log N := hLN
    _ = 1 / (ε * Real.log 2) * Real.log N * (n : ℝ) ^ (θ + ε) := e

/-- **Transfer at every rung**: the rung `θ ≥ 0` for `χ` gives it for the primitive `χ*`. -/
theorem psiThetaBound_primitive (χ : DirichletCharacter ℂ N) {θ : ℝ} (hθ : 0 ≤ θ) (h : PsiThetaBound χ θ) :
    PsiThetaBound χ.primitiveCharacter θ := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C + 1 / (ε * Real.log 2) * Real.log N, fun n hn => ?_⟩
  have hsub := psiChi_primitive_sub_le_rpow χ hθ hε n hn
  have htri : ‖psiChi χ.primitiveCharacter n‖
      ≤ ‖psiChi χ.primitiveCharacter n - psiChi χ n‖ + ‖psiChi χ n‖ := by
    have h := norm_add_le (psiChi χ.primitiveCharacter n - psiChi χ n) (psiChi χ n)
    rwa [sub_add_cancel] at h
  have hψ := hC n hn
  have e4 : (C + 1 / (ε * Real.log 2) * Real.log N) * (n : ℝ) ^ (θ + ε)
      = C * (n : ℝ) ^ (θ + ε) + 1 / (ε * Real.log 2) * Real.log N * (n : ℝ) ^ (θ + ε) := by ring
  rw [e4]
  linarith

/-- **Transfer back**: the rung `θ ≥ 0` for `χ*` gives it for `χ`. -/
theorem psiThetaBound_of_primitive (χ : DirichletCharacter ℂ N) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : PsiThetaBound χ.primitiveCharacter θ) : PsiThetaBound χ θ := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C + 1 / (ε * Real.log 2) * Real.log N, fun n hn => ?_⟩
  have hsub := psiChi_primitive_sub_le_rpow χ hθ hε n hn
  have htri : ‖psiChi χ n‖
      ≤ ‖psiChi χ.primitiveCharacter n‖ + ‖psiChi χ.primitiveCharacter n - psiChi χ n‖ := by
    have h := norm_sub_le (psiChi χ.primitiveCharacter n) (psiChi χ.primitiveCharacter n - psiChi χ n)
    rwa [sub_sub_cancel] at h
  have hψ := hC n hn
  have e4 : (C + 1 / (ε * Real.log 2) * Real.log N) * (n : ℝ) ^ (θ + ε)
      = C * (n : ℝ) ^ (θ + ε) + 1 / (ε * Real.log 2) * Real.log N * (n : ℝ) ^ (θ + ε) := by ring
  rw [e4]
  linarith

/-- For `Re s > 0`, a zero of `L(s, χ)` is a zero of `L(s, χ*)`: the Euler factors do not vanish. -/
theorem zero_primitive (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) : DirichletCharacter.LFunction χ.primitiveCharacter s = 0 := by
  rw [LFunction_eq_primitive χ hχ s, mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact hz
  · rw [Finset.prod_eq_zero_iff] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    exact absurd hp0 (eulerFactor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hs)

/-- **The strip theorem for every `χ ≠ 1`**, primitive or not: if `ψ(x, χ) = O(x^{θ+ε})` for every `ε > 0`, with
`0 ≤ θ ≤ 1`, then every zero of `L(s, χ)` with `Re s > 0` has `1 − θ ≤ Re s ≤ θ`. -/
theorem strip_of_psiThetaBound_any (χ : DirichletCharacter ℂ N) (h1 : χ ≠ 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hP : PsiThetaBound χ θ) {s : ℂ} (hs : 0 < s.re) (hz : DirichletCharacter.LFunction χ s = 0) :
    1 - θ ≤ s.re ∧ s.re ≤ θ :=
  strip_of_psiThetaBound χ.primitiveCharacter_isPrimitive (primitiveCharacter_ne_one χ h1) hθ0 hθ1
    (psiThetaBound_primitive χ hθ0 hP) hs (zero_primitive χ h1 hs hz)

/-- The rungs in `[0, 1]` that hold for `χ`. -/
def ladderSet (χ : DirichletCharacter ℂ N) : Set ℝ := {θ | 0 ≤ θ ∧ θ ≤ 1 ∧ PsiThetaBound χ θ}

/-- **The ladder exponent** `Θ(χ)`: the infimum of the rungs that hold. -/
noncomputable def ladderExp (χ : DirichletCharacter ℂ N) : ℝ := sInf (ladderSet χ)

theorem one_mem_ladderSet (χ : DirichletCharacter ℂ N) : (1 : ℝ) ∈ ladderSet χ :=
  ⟨zero_le_one, le_rfl, psiThetaBound_one χ⟩

theorem ladderSet_bddBelow (χ : DirichletCharacter ℂ N) : BddBelow (ladderSet χ) :=
  ⟨0, fun _ h => h.1⟩

theorem ladderExp_nonneg (χ : DirichletCharacter ℂ N) : 0 ≤ ladderExp χ := by
  unfold ladderExp
  exact le_csInf ⟨1, one_mem_ladderSet χ⟩ (fun _ h => h.1)

/-- `Θ(χ) ≤ 1`, unconditionally. -/
theorem ladderExp_le_one (χ : DirichletCharacter ℂ N) : ladderExp χ ≤ 1 :=
  csInf_le (ladderSet_bddBelow χ) (one_mem_ladderSet χ)

theorem ladderExp_le_of_psiThetaBound (χ : DirichletCharacter ℂ N) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hP : PsiThetaBound χ θ) : ladderExp χ ≤ θ :=
  csInf_le (ladderSet_bddBelow χ) ⟨h0, h1, hP⟩

/-- Every rung above `Θ(χ)` holds. -/
theorem psiThetaBound_of_ladderExp_lt (χ : DirichletCharacter ℂ N) {θ : ℝ} (h : ladderExp χ < θ) :
    PsiThetaBound χ θ := by
  have h' : sInf (ladderSet χ) < θ := h
  obtain ⟨θ', hθ', hlt⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_ladderSet χ⟩ h'
  exact psiThetaBound_mono χ hlt.le hθ'.2.2

/-- **Zero-free right of the ladder exponent**: `L(s, χ) ≠ 0` for `Re s > Θ(χ)`. -/
theorem zeroFreeRight_ladderExp (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : ZeroFreeRight χ (ladderExp χ) := by
  intro s hs
  by_cases h : 1 < s.re
  · exact LFunction_ne_zero_right χ hχ h
  · push_neg at h
    have h0 := ladderExp_nonneg χ
    have hlt : ladderExp χ < (ladderExp χ + s.re) / 2 := by linarith
    have hθs : (ladderExp χ + s.re) / 2 < s.re := by linarith
    have hθ1 : (ladderExp χ + s.re) / 2 ≤ 1 := by linarith [ladderExp_le_one χ]
    have hθ0 : 0 ≤ (ladderExp χ + s.re) / 2 := by linarith
    exact zeroFreeRight_of_psiThetaBound χ hχ hθ0 hθ1 (psiThetaBound_of_ladderExp_lt χ hlt) s hθs

theorem ladderSet_inv (χ : DirichletCharacter ℂ N) : ladderSet χ⁻¹ = ladderSet χ := by
  ext θ
  constructor
  · rintro ⟨h0, h1, hP⟩
    exact ⟨h0, h1, (psiThetaBound_inv_iff χ).mp hP⟩
  · rintro ⟨h0, h1, hP⟩
    exact ⟨h0, h1, psiThetaBound_inv χ hP⟩

/-- `Θ(χ⁻¹) = Θ(χ)`. -/
theorem ladderExp_inv (χ : DirichletCharacter ℂ N) : ladderExp χ⁻¹ = ladderExp χ := by
  unfold ladderExp
  rw [ladderSet_inv]

theorem ladderSet_primitive (χ : DirichletCharacter ℂ N) : ladderSet χ.primitiveCharacter = ladderSet χ := by
  ext θ
  constructor
  · rintro ⟨h0, h1, hP⟩
    exact ⟨h0, h1, psiThetaBound_of_primitive χ h0 hP⟩
  · rintro ⟨h0, h1, hP⟩
    exact ⟨h0, h1, psiThetaBound_primitive χ h0 hP⟩

/-- `Θ(χ*) = Θ(χ)`: a character and its primitive character sit on the same rung. -/
theorem ladderExp_primitive (χ : DirichletCharacter ℂ N) : ladderExp χ.primitiveCharacter = ladderExp χ := by
  unfold ladderExp
  rw [ladderSet_primitive]

/-- **The strip at the ladder exponent**, every `χ ≠ 1`: each zero of `L(s, χ)` with `Re s > 0` has
`1 − Θ(χ) ≤ Re s ≤ Θ(χ)`. -/
theorem strip_ladderExp (χ : DirichletCharacter ℂ N) (h1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) : 1 - ladderExp χ ≤ s.re ∧ s.re ≤ ladderExp χ := by
  have hp1 := primitiveCharacter_ne_one χ h1
  have hR := zeroFreeRight_ladderExp χ.primitiveCharacter hp1
  have hRi := zeroFreeRight_ladderExp χ.primitiveCharacter⁻¹ (inv_ne_one.mpr hp1)
  rw [ladderExp_inv] at hRi
  have h := strip_of_zeroFreeRight χ.primitiveCharacter_isPrimitive hp1 hR hRi hs (zero_primitive χ h1 hs hz)
  rw [ladderExp_primitive] at h
  exact h

/-- **The converse direction at the level of exponents**: one zero of `L(s, χ)` with `Re s > 0` forces
`Θ(χ) ≥ 1/2`; no bound on `ψ(x, χ)` can be better than `x^{1/2}`. -/
theorem half_le_ladderExp_of_zero (χ : DirichletCharacter ℂ N) (h1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) : 1 / 2 ≤ ladderExp χ := by
  have h := strip_ladderExp χ h1 hs hz
  linarith [h.1, h.2]

/-- A zero `ρ` bounds every rung from below: `ψ(x, χ) = O(x^{θ+ε})` forces `θ ≥ max(Re ρ, 1 − Re ρ)`. -/
theorem rung_ge_of_zero (χ : DirichletCharacter ℂ N) (h1 : χ ≠ 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hP : PsiThetaBound χ θ) {s : ℂ} (hs : 0 < s.re) (hz : DirichletCharacter.LFunction χ s = 0) :
    s.re ≤ θ ∧ 1 - s.re ≤ θ := by
  have hr1 := re_lt_one_of_zero χ h1 hz
  by_cases hθ1 : θ ≤ 1
  · have h := strip_of_psiThetaBound_any χ h1 hθ0 hθ1 hP hs hz
    exact ⟨h.2, by linarith [h.1]⟩
  · push_neg at hθ1
    exact ⟨by linarith, by linarith⟩

/-- **GRH from the ladder exponent**: `Θ(χ) ≤ 1/2` gives GRH for `χ`. -/
theorem grhChi_of_ladderExp_le_half (χ : DirichletCharacter ℂ N) (h1 : χ ≠ 1) (h : ladderExp χ ≤ 1 / 2) :
    GRHChi χ := by
  intro s hs hz
  have hst := strip_ladderExp χ h1 hs hz
  apply le_antisymm <;> linarith [hst.1, hst.2]

/-- The twisted bound at `1/2` gives `Θ(χ) ≤ 1/2`. -/
theorem ladderExp_le_half_of_psiChiBoundEps (χ : DirichletCharacter ℂ N) (hP : PsiChiBoundEps χ) :
    ladderExp χ ≤ 1 / 2 :=
  ladderExp_le_of_psiThetaBound χ (by norm_num) (by norm_num) ((psiThetaBound_half_iff χ).mpr hP)

/-- **The exponent pinned**: with one zero of `L(s, χ)` in `Re s > 0`, the twisted bound at `1/2` gives
`Θ(χ) = 1/2` exactly. -/
theorem ladderExp_eq_half (χ : DirichletCharacter ℂ N) (h1 : χ ≠ 1) (hP : PsiChiBoundEps χ) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) : ladderExp χ = 1 / 2 :=
  le_antisymm (ladderExp_le_half_of_psiChiBoundEps χ hP) (half_le_ladderExp_of_zero χ h1 hs hz)

end AST.LEFM.RH
