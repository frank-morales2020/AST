import AST.VonKochRH
import AST.LadderConverse

/-!
# AST.LEFM — the ζ ladder (Stage 1)

For `1/2 ≤ θ ≤ 1`:  `ζ` has no zero on `Re s > θ`  ⟺  `ψ(n) = n + O(n^{θ+ε})` for every `ε > 0` (`zetaLadder_iff`).

* Ladder direction (`zetaZeroFreeRight_of_psiThetaBound`): with `c(k) = Λ(k) − 1 + δ(k)` the partial sums are
  `ψ(n) − n + 1 = O(n^{θ+ε})`, so `G(s) = s M(−s) + ζ(s) − 1` (`M` the Mellin transform of the step function) is
  analytic on `Re s > θ`, `s ≠ 1`, and equals `−ζ'/ζ` for `Re s > 2` (`zlG_eq`, `zlG_analytic`); the identity theorem
  and the order of vanishing on two convex regions (V12 `zeta_ne_zero_of_continuation`) exclude zeros.
* Converse (`psiThetaBound_of_zetaZeroFreeRight`): `f(s) = 3 Z(s)/s`, `Z(s) = (s − 1) ζ(s)`, grows linearly and
  `|f(2+it)| ≥ 1/3`, so `f'/f = O(|t|^ε)` on `θ + ε ≤ σ ≤ 2` (V32 `lc_logDeriv_small`); the smoothed Perron identity of
  V29 holds on `Re s = 2` with no hypothesis (`zl_diff_eq`), moves to `Re s = θ + e` (`zl_smoothed_bound`), and the
  weight is removed with `δ = n^{θ−1}` (V29 `vk_psi_le_S`, `vk_S_le_psi`, `vk_I_ge`, `vk_I_le`).
* The rung `θ = 1` is unconditional (`psiThetaBoundZeta_one`); the rung `θ = 1/2` is RH
  (`riemannHypothesis_iff_psiThetaBoundZeta_half`). The left edge `s ↦ 1 − s` is kept separate
  (`zetaStrip_of_zeroFreeRight`). The best proved rung `Θ(ζ)` lies in `[1/2, 1]` (`zetaLadderExp_le_one`,
  `half_le_zetaLadderExp`); `Θ(ζ) = 1/2` with the rung attained is RH.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics

namespace AST.LEFM.RH

/-- Rung `θ` for `ζ`: `|ψ(n) − n| ≤ C_ε n^{θ+ε}` for every `ε > 0`. -/
def PsiThetaBoundZeta (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |psiN n - (n : ℝ)| ≤ C * (n : ℝ) ^ (θ + ε)

/-- Right edge for `ζ`: no zero on `Re s > θ`. -/
def ZetaZeroFreeRight (θ : ℝ) : Prop :=
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

/-! ### Bookkeeping -/

theorem psiThetaBoundZeta_mono {θ θ' : ℝ} (h : θ ≤ θ') :
    PsiThetaBoundZeta θ → PsiThetaBoundZeta θ' := by
  intro hP ε hε
  obtain ⟨C, hC⟩ := hP ε hε
  refine ⟨max C 0, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := hC n hn
  have h2 : C * (n : ℝ) ^ (θ + ε) ≤ max C 0 * (n : ℝ) ^ (θ + ε) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h3 : (n : ℝ) ^ (θ + ε) ≤ (n : ℝ) ^ (θ' + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc |psiN n - (n : ℝ)| ≤ max C 0 * (n : ℝ) ^ (θ + ε) := h1.trans h2
    _ ≤ max C 0 * (n : ℝ) ^ (θ' + ε) := mul_le_mul_of_nonneg_left h3 (le_max_right _ _)

theorem psiThetaBoundZeta_half_iff : PsiThetaBoundZeta (1 / 2) ↔ PsiBoundEps := Iff.rfl

theorem psiN_nonneg (n : ℕ) : 0 ≤ psiN n := Finset.sum_nonneg fun k _ => vonM_nonneg k

theorem psiN_le (n : ℕ) : psiN n ≤ n * Real.log n := by
  unfold psiN
  calc ∑ k ∈ Finset.Icc 1 n, vonM k ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log n := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        rw [vonM_eq]
        refine (ArithmeticFunction.vonMangoldt_le_log).trans ?_
        exact Real.log_le_log (by exact_mod_cast hk'.1) (by exact_mod_cast hk'.2)
    _ = n * Real.log n := by simp

theorem psiThetaBoundZeta_one : PsiThetaBoundZeta 1 := by
  intro ε hε
  refine ⟨1 / ε + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn0.le hε
  have hpow : (n : ℝ) * (n : ℝ) ^ ε = (n : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h0 := psiN_nonneg n
  have h1 := psiN_le n
  have h2 : psiN n ≤ 1 / ε * (n : ℝ) ^ (1 + ε) := by
    calc psiN n ≤ n * Real.log n := h1
      _ ≤ n * ((n : ℝ) ^ ε / ε) := mul_le_mul_of_nonneg_left hlog hn0.le
      _ = 1 / ε * ((n : ℝ) * (n : ℝ) ^ ε) := by ring
      _ = 1 / ε * (n : ℝ) ^ (1 + ε) := by rw [hpow]
  rw [abs_le]
  constructor <;> nlinarith

theorem zetaZeroFreeRight_one : ZetaZeroFreeRight 1 := fun _ hs => riemannZeta_ne_zero_of_one_lt_re hs

/-! ### Left edge, kept separate -/

theorem zetaStrip_of_zeroFreeRight (θ : ℝ) (h : ZetaZeroFreeRight θ) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → 1 - θ ≤ ρ.re ∧ ρ.re ≤ θ := by
  intro ρ hρ hpos
  have h1 : riemannZeta (1 - ρ) = 0 := zeta_zero_one_sub hρ (not_trivial_of_re_pos hpos)
  constructor
  · by_contra hc
    push Not at hc
    exact h (1 - ρ) (by rw [Complex.sub_re, Complex.one_re]; linarith) h1
  · by_contra hc
    push Not at hc
    exact h ρ hc hρ

theorem riemannHypothesis_iff_zetaZeroFreeRight_half : RiemannHypothesis ↔ ZetaZeroFreeRight (1 / 2) := by
  constructor
  · intro hRH s hs
    exact zeta_ne_zero_of_RH hRH hs
  · intro hZ
    apply riemannHypothesis_iff_tailHypothesis.mpr
    apply tailHypothesis_iff_no_tail_zero_re_gt_half.mpr
    intro s h1 _ hT
    have hpos : 0 < s.re := by linarith
    exact hZ s h1 ((zeta_eq_zero_iff_tail_eq_zero hpos).mpr hT)

/-! ### Ladder direction: `ψ(n) = n + O(n^{θ+ε})` ⟹ `ζ ≠ 0` on `Re s > θ` -/

/-- `c(k) = Λ(k) − 1 + δ(k)`; its partial sums are `ψ(n) − n + 1`, and `c(1) = 0`. -/
noncomputable def zlCoef (k : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) - 1 + LSeries.delta k

theorem zlCoef_one : zlCoef 1 = 0 := by
  simp [zlCoef, ArithmeticFunction.vonMangoldt_apply_one, LSeries.delta]

theorem sum_zlCoef (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, zlCoef k = ((psiN n - n + 1 : ℝ) : ℂ) := by
  have hδ : ∑ k ∈ Finset.Icc 1 n, LSeries.delta k = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp [LSeries.delta]
    · intro b _ hb
      simp [LSeries.delta, hb]
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) h
  have hψ : (psiN n : ℂ) = ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) := by
    unfold psiN; push_cast; simp only [vonM_eq]
  unfold zlCoef
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hδ]
  push_cast
  rw [hψ]
  simp

noncomputable def zlStep (t : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, zlCoef k

theorem zlStep_zero_of_le_one (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : zlStep x = 0 := by
  have hfl : ⌊x⌋₊ ≤ 1 := le_trans (Nat.floor_le_floor hx1) (by simp)
  unfold zlStep
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfl with h | h
  · rw [h]; simp
  · rw [h, Finset.Icc_self, Finset.sum_singleton, zlCoef_one]

theorem zlStep_eventually_zero : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), zlStep t = 0 := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun x hx => ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with t ht
  exact zlStep_zero_of_le_one t ht.1 ht.2.le

theorem zlStep_isBigO_zero (b : ℝ) : zlStep =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (· ^ (-b)) := by
  apply IsBigO.of_bound 0
  filter_upwards [zlStep_eventually_zero] with t ht
  rw [ht]; simp

theorem zlStep_locInt : LocallyIntegrableOn zlStep (Set.Ioi 0) := by
  show LocallyIntegrableOn (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, zlCoef k) (Set.Ioi 0)
  have hg : LocallyIntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Ici 0) :=
    continuous_const.locallyIntegrable.locallyIntegrableOn _
  have h := locallyIntegrableOn_mul_sum_Icc zlCoef (m := 1) (le_refl (0 : ℝ)) hg
  have h2 := h.mono_set Set.Ioi_subset_Ici_self
  simpa only [one_mul] using h2

/-- The rung gives `‖Σ_{k ≤ t} c(k)‖ ≤ (|C| + 1) t^{θ+ε}` for `t ≥ 1`. -/
theorem zlStep_bound {θ : ℝ} (hP : PsiThetaBoundZeta θ) {ε : ℝ} (hε : 0 < ε) (hθε : 0 ≤ θ + ε) :
    ∃ K : ℝ, ∀ t : ℝ, 1 ≤ t → ‖zlStep t‖ ≤ K * t ^ (θ + ε) := by
  obtain ⟨C, hC⟩ := hP ε hε
  refine ⟨|C| + 1, fun t ht => ?_⟩
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hn1 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hn
  have hnt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  unfold zlStep
  rw [sum_zlCoef _ hn, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hC _ hn
  have hp1 : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) ^ (θ + ε) := Real.one_le_rpow hn1 hθε
  have hp2 : (⌊t⌋₊ : ℝ) ^ (θ + ε) ≤ t ^ (θ + ε) := Real.rpow_le_rpow (by linarith) hnt hθε
  have h2 : C * (⌊t⌋₊ : ℝ) ^ (θ + ε) ≤ |C| * (⌊t⌋₊ : ℝ) ^ (θ + ε) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  calc |psiN ⌊t⌋₊ - (⌊t⌋₊ : ℝ) + 1| ≤ |psiN ⌊t⌋₊ - (⌊t⌋₊ : ℝ)| + 1 := by
        have := abs_add_le (psiN ⌊t⌋₊ - (⌊t⌋₊ : ℝ)) 1; rwa [abs_one] at this
    _ ≤ |C| * (⌊t⌋₊ : ℝ) ^ (θ + ε) + (⌊t⌋₊ : ℝ) ^ (θ + ε) := by linarith
    _ = (|C| + 1) * (⌊t⌋₊ : ℝ) ^ (θ + ε) := by ring
    _ ≤ (|C| + 1) * t ^ (θ + ε) := mul_le_mul_of_nonneg_left hp2 (by positivity)

theorem zlStep_isBigO {θ : ℝ} (hP : PsiThetaBoundZeta θ) {ε : ℝ} (hε : 0 < ε) (hθε : 0 ≤ θ + ε) :
    zlStep =O[atTop] fun t : ℝ => t ^ (θ + ε) := by
  obtain ⟨K, hK⟩ := zlStep_bound hP hε hθε
  apply IsBigO.of_bound K
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact hK t ht

theorem zlCoef_eq : zlCoef = (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℂ) - 1)) + LSeries.delta := by
  funext k
  simp [zlCoef]

theorem LSeriesSummable_zlCoef {s : ℂ} (hs : 1 < s.re) : LSeriesSummable zlCoef s := by
  rw [zlCoef_eq]
  exact ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)).add
    (LSeriesSummable_deltaFn s)

theorem LSeries_zlCoef {s : ℂ} (hs : 1 < s.re) :
    LSeries zlCoef s = - deriv riemannZeta s / riemannZeta s - riemannZeta s + 1 := by
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h1 : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  have hsub : LSeriesSummable (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ) - 1) s := hΛ.sub h1
  have hsplit : LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ) - 1) s
      = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s - LSeries 1 s := LSeries_sub hΛ h1
  rw [zlCoef_eq, LSeries_add hsub (LSeriesSummable_deltaFn s), LSeries_delta, hsplit,
    LSeries_one_eq_riemannZeta hs, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  simp

noncomputable def zlM : ℂ → ℂ := mellin zlStep

/-- The continuation `G(s) = s M(−s) + ζ(s) − 1` of `−ζ'/ζ`. -/
noncomputable def zlG (s : ℂ) : ℂ := s * zlM (-s) + riemannZeta s - 1

theorem zlM_eq_integral (s : ℂ) :
    zlM (-s) = ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, zlCoef k) * (t : ℂ) ^ (-(s + 1)) := by
  unfold zlM mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi zero_le_one) ?_]
  · congr 1
    funext t
    rw [smul_eq_mul, mul_comm, show (-s - 1 : ℂ) = -(s + 1) by ring]
    try rfl
  · intro x hx
    simp only [Set.mem_diff, Set.mem_Ioi, not_lt] at hx
    rw [zlStep_zero_of_le_one x hx.1 hx.2, smul_zero]

theorem zlG_eq {θ : ℝ} (hP : PsiThetaBoundZeta θ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {s : ℂ} (hs : 2 < s.re) :
    zlG s = - deriv riemannZeta s / riemannZeta s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, zlCoef k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (θ + 1) := by
    have h := (zlStep_isBigO hP one_pos (by linarith)).comp_tendsto tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, zlStep, Nat.floor_natCast] using h
  have hint := LSeries_eq_mul_integral zlCoef (by linarith : (0 : ℝ) ≤ θ + 1) (by linarith)
    (LSeriesSummable_zlCoef (by linarith)) hO
  have hL : LSeries zlCoef s = s * zlM (-s) := by rw [hint, zlM_eq_integral]
  have hL2 := LSeries_zlCoef (s := s) (by linarith)
  unfold zlG
  rw [← hL, hL2]
  ring

theorem zlG_analytic {θ : ℝ} (hP : PsiThetaBoundZeta θ) (hθ : 0 ≤ θ) :
    AnalyticOnNhd ℂ zlG {s : ℂ | θ < s.re ∧ s ≠ 1} := by
  have hopen : IsOpen {s : ℂ | θ < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  apply DifferentiableOn.analyticOnNhd _ hopen
  intro s hs
  obtain ⟨hs1, hs2⟩ := hs
  apply DifferentiableAt.differentiableWithinAt
  have hre : (-s).re = -s.re := Complex.neg_re s
  have hδpos : 0 < (s.re - θ) / 2 := by linarith
  have hmel : DifferentiableAt ℂ zlM (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow (a := -(θ + (s.re - θ) / 2)) (b := -s.re - 1) zlStep_locInt
    · simpa only [neg_neg] using zlStep_isBigO hP hδpos (by linarith)
    · rw [hre]; linarith
    · exact zlStep_isBigO_zero _
    · rw [hre]; linarith
  have hζ := differentiableAt_riemannZeta hs2
  unfold zlG
  exact ((differentiableAt_id.mul (hmel.comp s differentiableAt_id.neg)).add hζ).sub_const 1

/-- The two convex regions for `θ`. -/
def zlUp (θ : ℝ) : Set ℂ := {s | θ < s.re ∧ s.re - 1 < s.im}
def zlDown (θ : ℝ) : Set ℂ := {s | θ < s.re ∧ s.re - 1 < -s.im}

theorem isOpen_zlUp (θ : ℝ) : IsOpen (zlUp θ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.sub continuous_const) Complex.continuous_im)

theorem isOpen_zlDown (θ : ℝ) : IsOpen (zlDown θ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.sub continuous_const) Complex.continuous_im.neg)

theorem convex_zlUp (θ : ℝ) : Convex ℝ (zlUp θ) := by
  intro x hx y hy a b ha hb hab
  simp only [zlUp, Set.mem_setOf_eq] at hx hy ⊢
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have e2 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [e1, e2]
  constructor
  · have := convex_comb_pos ha hb hab (by linarith [hx.1] : 0 < x.re - θ) (by linarith [hy.1] : 0 < y.re - θ)
    have hθab : θ * a + θ * b = θ := by rw [← mul_add, hab, mul_one]
    nlinarith
  · have := convex_comb_pos ha hb hab (by linarith [hx.2] : 0 < x.im - (x.re - 1))
      (by linarith [hy.2] : 0 < y.im - (y.re - 1))
    nlinarith

theorem convex_zlDown (θ : ℝ) : Convex ℝ (zlDown θ) := by
  intro x hx y hy a b ha hb hab
  simp only [zlDown, Set.mem_setOf_eq] at hx hy ⊢
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have e2 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [e1, e2]
  constructor
  · have := convex_comb_pos ha hb hab (by linarith [hx.1] : 0 < x.re - θ) (by linarith [hy.1] : 0 < y.re - θ)
    have hθab : θ * a + θ * b = θ := by rw [← mul_add, hab, mul_one]
    nlinarith
  · have := convex_comb_pos ha hb hab (by linarith [hx.2] : 0 < -x.im - (x.re - 1))
      (by linarith [hy.2] : 0 < -y.im - (y.re - 1))
    nlinarith

theorem one_not_mem_zlUp (θ : ℝ) : (1 : ℂ) ∉ zlUp θ := by
  intro h
  simp only [zlUp, Set.mem_setOf_eq, Complex.one_re, Complex.one_im] at h
  linarith [h.2]

theorem one_not_mem_zlDown (θ : ℝ) : (1 : ℂ) ∉ zlDown θ := by
  intro h
  simp only [zlDown, Set.mem_setOf_eq, Complex.one_re, Complex.one_im] at h
  linarith [h.2]

/-- **Ladder for ζ.** `ψ(n) = n + O(n^{θ+ε})` ⟹ `ζ ≠ 0` on `Re s > θ`. -/
theorem zetaZeroFreeRight_of_psiThetaBound (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) :
    PsiThetaBoundZeta θ → ZetaZeroFreeRight θ := by
  intro hP s hs
  have hθ0 : 0 ≤ θ := by linarith
  have hG := zlG_analytic hP hθ0
  have hGeq : ∀ z : ℂ, 2 < z.re → deriv riemannZeta z = -zlG z * riemannZeta z := by
    intro z hz
    have hnz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    rw [zlG_eq hP hθ0 hθ1 hz]
    field_simp
  have hsubU : zlUp θ ⊆ {s : ℂ | θ < s.re ∧ s ≠ 1} := fun z hz =>
    ⟨hz.1, fun h => one_not_mem_zlUp θ (h ▸ hz)⟩
  have hsubD : zlDown θ ⊆ {s : ℂ | θ < s.re ∧ s ≠ 1} := fun z hz =>
    ⟨hz.1, fun h => one_not_mem_zlDown θ (h ▸ hz)⟩
  have hzU : (⟨3, 3⟩ : ℂ) ∈ zlUp θ := ⟨by show θ < 3; linarith, by show (3 : ℝ) - 1 < 3; norm_num⟩
  have hzD : (⟨3, -3⟩ : ℂ) ∈ zlDown θ := ⟨by show θ < 3; linarith, by show (3 : ℝ) - 1 < -(-3); norm_num⟩
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  rcases le_or_gt 0 s.im with him | him
  · exact zeta_ne_zero_of_continuation (isOpen_zlUp θ) (convex_zlUp θ).isPreconnected
      (one_not_mem_zlUp θ) hzU (by norm_num) (hG.mono hsubU) (fun t _ ht => hGeq t ht) s
      ⟨hs, by linarith⟩
  · exact zeta_ne_zero_of_continuation (isOpen_zlDown θ) (convex_zlDown θ).isPreconnected
      (one_not_mem_zlDown θ) hzD (by norm_num) (hG.mono hsubD) (fun t _ ht => hGeq t ht) s
      ⟨hs, by linarith⟩

/-! ### Converse for ζ: `ζ ≠ 0` on `Re s > θ` ⟹ `ψ(n) = n + O(n^{θ+ε})` -/

theorem zlZ_ne_zero {θ : ℝ} (hZ : ZetaZeroFreeRight θ) {s : ℂ} (hs : θ < s.re) : vkZ s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, vkZ_one]; exact one_ne_zero
  · rw [vkZ_eq h1]; exact mul_ne_zero (sub_ne_zero.mpr h1) (hZ s hs)

/-- On `Re s = 2` the identity needs no hypothesis: `ζ ≠ 0` there. -/
theorem zl_logDeriv_eq_A_line (t : ℝ) :
    LSeries vkLam (vkLine 2 t) = vkA (vkLine 2 t) + 1 / (vkLine 2 t - 1) := by
  have hre : 1 < (vkLine 2 t).re := by rw [vkLine_re]; norm_num
  have hne : vkLine 2 t ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [vkLine_re] at this; norm_num at this
  rw [vkA_eq hne (riemannZeta_ne_zero_of_one_lt_re hre),
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
  ring

theorem zl_diff_eq {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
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
    rw [zl_logDeriv_eq_A_line t]; ring
  · refine (hKA.add hK1).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    rw [zl_logDeriv_eq_A_line t]; ring

/-- `‖Z(s)‖ ≤ 1 + 3K ‖s‖²` on `Re s > 1/2`, `Z(s) = (s − 1) ζ(s)`. -/
theorem zl_Z_norm_le {z : ℂ} (hz : 1 / 2 < z.re) :
    ‖vkZ z‖ ≤ 1 + 3 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) * ‖z‖ ^ 2 := by
  set K : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) with hKdef
  have hK : 0 ≤ K := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  have hz0 : 1 / 2 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
  by_cases h1 : z = 1
  · subst h1; rw [vkZ_one, norm_one]; nlinarith [norm_nonneg (1 : ℂ)]
  · have hne : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
    rw [vkZ_eq h1, norm_mul]
    have hζ := riemannZeta_norm_le hz h1
    have hz1 : ‖z - 1‖ ≤ 3 * ‖z‖ := by
      have := norm_sub_le z 1; rw [norm_one] at this; linarith
    calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ ‖z - 1‖ * (1 / ‖z - 1‖ + ‖z‖ * K) :=
          mul_le_mul_of_nonneg_left hζ hne.le
      _ = 1 + ‖z - 1‖ * ‖z‖ * K := by field_simp
      _ ≤ 1 + 3 * ‖z‖ * ‖z‖ * K := by gcongr
      _ = 1 + 3 * K * ‖z‖ ^ 2 := by ring

/-- `f(s) = 3 Z(s)/s`: linear growth and `|f(2+it)| ≥ 1/3`, so `lc_logDeriv_small` applies. -/
noncomputable def zlF (s : ℂ) : ℂ := 3 * vkZ s / s

theorem zl_A_bound {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hZ : ZetaZeroFreeRight θ) {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, θ + e ≤ s.re → s.re ≤ 2 → ‖vkA s‖ ≤ K * (1 + |s.im|) ^ e := by
  set K0 : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) with hK0def
  have hK0 : 0 ≤ K0 := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  have hne0 : ∀ z : ℂ, θ < z.re → z ≠ 0 := by
    intro z hz h; rw [h, Complex.zero_re] at hz; linarith
  have hd : ∀ z : ℂ, θ < z.re → DifferentiableAt ℂ zlF z := fun z hz =>
    ((vkZ_differentiable z).const_mul 3).div differentiableAt_id (hne0 z hz)
  have hz : ∀ z : ℂ, θ < z.re → zlF z ≠ 0 := fun z hz =>
    div_ne_zero (mul_ne_zero (by norm_num) (zlZ_ne_zero hZ hz)) (hne0 z hz)
  have hc2 : ∀ t : ℝ, (1 : ℝ) / 3 ≤ ‖zlF (2 + (t : ℂ) * Complex.I)‖ := by
    intro t
    set w : ℂ := 2 + (t : ℂ) * Complex.I with hw
    have hw1 : w ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [hw] at this
    have hwre : w.re = 2 := by simp [hw]
    have hw0 : 0 < ‖w‖ := by linarith [Complex.re_le_norm w]
    have hm1 : 1 ≤ ‖w - 1‖ := by
      have := Complex.re_le_norm (w - 1); rw [sub_re, hwre, one_re] at this; linarith
    have hww : ‖w‖ ≤ 2 * ‖w - 1‖ := by
      have := norm_add_le (w - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
    have hζ := zeta_norm_ge_re_two t
    unfold zlF
    rw [vkZ_eq hw1, norm_div, norm_mul, norm_mul, le_div_iff₀ hw0]
    have : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [this]
    nlinarith [norm_nonneg (riemannZeta w)]
  set B' : ℝ := 12 + 9 * K0 with hB'def
  have hB' : 1 ≤ B' := by linarith
  have hg : ∀ z : ℂ, θ < z.re → ‖zlF z‖ ≤ B' * ‖z‖ := by
    intro z hz'
    have hz2 : 1 / 2 < z.re := by linarith
    have hzn : 1 / 2 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
    have hzp : 0 < ‖z‖ := by linarith
    have hZb := zl_Z_norm_le hz2
    unfold zlF
    rw [norm_div, norm_mul, div_le_iff₀ hzp]
    have : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [this]
    have hsq : (1 : ℝ) / 4 ≤ ‖z‖ ^ 2 := by nlinarith
    rw [← hK0def] at hZb
    nlinarith
  have hld := lc_logDeriv_small zlF hθ hθ1 hB' hd hz hc2 hg e he
  obtain ⟨K, hK0', hK⟩ := lc_G_bound zlF hθ he hd hz hld
  refine ⟨K + 2, by linarith, fun s h1 h2 => ?_⟩
  have hsθ : θ < s.re := by linarith
  have hs0 : s ≠ 0 := hne0 s hsθ
  have hZs : vkZ s ≠ 0 := zlZ_ne_zero hZ hsθ
  have hderiv : deriv zlF s = 3 * (deriv vkZ s * s - vkZ s * 1) / s ^ 2 := by
    have h : HasDerivAt (fun z : ℂ => 3 * vkZ z / z)
        ((3 * deriv vkZ s * s - 3 * vkZ s * 1) / s ^ 2) s :=
      ((vkZ_differentiable s).hasDerivAt.const_mul 3).div (hasDerivAt_id' s) hs0
    rw [show zlF = fun z => 3 * vkZ z / z from rfl, h.deriv]; ring
  have hA : vkA s = -deriv zlF s / zlF s - 1 / s := by
    unfold vkA
    rw [hderiv]; unfold zlF
    field_simp
    ring
  have hs2 : ‖1 / s‖ ≤ 2 := by
    rw [norm_div, norm_one]
    have : 1 / 2 ≤ ‖s‖ := by linarith [Complex.re_le_norm s]
    rw [div_le_iff₀ (by linarith)]; linarith
  have hone : (1 : ℝ) ≤ (1 + |s.im|) ^ e := Real.one_le_rpow (by linarith [abs_nonneg s.im]) he.le
  rw [hA]
  calc ‖-deriv zlF s / zlF s - 1 / s‖ ≤ ‖-deriv zlF s / zlF s‖ + ‖1 / s‖ := norm_sub_le _ _
    _ ≤ K * (1 + |s.im|) ^ e + 2 := add_le_add (hK s h1 h2) hs2
    _ ≤ (K + 2) * (1 + |s.im|) ^ e := by nlinarith

theorem zl_smoothed_bound {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hZ : ZetaZeroFreeRight θ) {e : ℝ} (he : 0 < e)
    (he4 : e ≤ 1 / 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x δ : ℝ, 1 ≤ x → 0 < δ → δ ≤ 1 →
      |(∑' n : ℕ, ArithmeticFunction.vonMangoldt n * vkW δ (n / x)) - ∫ u : ℝ in Ioi 1, vkW δ (u / x)|
        ≤ B * x ^ (θ + e) * δ ^ (-(2 * e)) := by
  obtain ⟨KA, hKA0, hKA⟩ := zl_A_bound hθ hθ1 hZ he
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + e)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun t => by positivity
  refine ⟨1 / (2 * Real.pi) * (576 * KA * J), by positivity, ?_⟩
  intro x δ hx hδ hδ1
  have hx0 : 0 < x := by linarith
  set σ0 : ℝ := θ + e with hσ0
  set f : ℂ → ℂ := fun s => vkK δ x s * vkA s with hf
  have hfa : ∀ s : ℂ, θ < s.re → DifferentiableAt ℂ f s := by
    intro s hre
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hx0.ne'))
    have h2 := vkPhi_differentiableAt hδ (s := s) (by linarith)
    have hdz : DifferentiableAt ℂ (deriv vkZ) s := ((vkZ_differentiable.analyticAt s).deriv).differentiableAt
    have h3 : DifferentiableAt ℂ vkA s := hdz.neg.div (vkZ_differentiable s) (zlZ_ne_zero hZ hre)
    exact (h1.mul h2).mul h3
  have hfd : DifferentiableOn ℂ f {s : ℂ | σ0 ≤ s.re ∧ s.re ≤ 2} := fun s hs =>
    (hfa s (by linarith [hs.1])).differentiableWithinAt
  have hbd : ∀ s : ℂ, σ0 ≤ s.re → s.re ≤ 2 →
      ‖f s‖ ≤ (x ^ (2 : ℝ) * 576 * δ ^ (-(2 * e)) * KA) * (1 + |s.im|) ^ (-(1 + e)) := by
    intro s h1 h2
    refine (lc_strip_bound vkA hθ he (by linarith) hKA0 hKA hδ hδ1 hx s h1 h2).trans ?_
    gcongr
  have hshift := vk_shift f (a := σ0) (b := 2) (by linarith) (by linarith : (1 : ℝ) < 1 + e) hfd hbd
  have hcont2 : Continuous (fun t : ℝ => f (vkLine 2 t)) := by
    rw [continuous_iff_continuousAt]; intro t
    exact ((hfa _ (by rw [vkLine_re]; linarith)).continuousAt).comp (vkLine_continuous 2).continuousAt
  have hKAint : Integrable (fun t : ℝ => vkK δ x (vkLine 2 t) * vkA (vkLine 2 t)) := by
    refine (vk_dom_integrable (r := 1 + e) (by linarith) (x ^ (2 : ℝ) * 576 * δ ^ (-(2 * e)) * KA)).mono'
      hcont2.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have := hbd (vkLine 2 t) (by rw [vkLine_re]; linarith) (by rw [vkLine_re])
    rwa [vkLine_im] at this
  have hid := zl_diff_eq hδ hδ1 hx0 hKAint
  have hline : ∀ t : ℝ, ‖f (vkLine σ0 t)‖ ≤ (x ^ σ0 * 576 * δ ^ (-(2 * e)) * KA) * (1 + |t|) ^ (-(1 + e)) := by
    intro t
    have := lc_strip_bound vkA hθ he (by linarith) hKA0 hKA hδ hδ1 hx (vkLine σ0 t) (by rw [vkLine_re])
      (by rw [vkLine_re]; linarith)
    rwa [vkLine_re, vkLine_im] at this
  have hnorm : ‖∫ t : ℝ, f (vkLine σ0 t)‖ ≤ (x ^ σ0 * 576 * δ ^ (-(2 * e)) * KA) * J := by
    calc ‖∫ t : ℝ, f (vkLine σ0 t)‖ ≤ ∫ t : ℝ, (x ^ σ0 * 576 * δ ^ (-(2 * e)) * KA) * (1 + |t|) ^ (-(1 + e)) :=
          norm_integral_le_of_norm_le (vk_dom_integrable (r := 1 + e) (by linarith) _)
            (Eventually.of_forall hline)
      _ = _ := by rw [integral_const_mul]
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
      ≤ 1 / (2 * Real.pi) * ((x ^ σ0 * 576 * δ ^ (-(2 * e)) * KA) * J) := by gcongr
    _ = _ := by ring

/-- **Converse for ζ.** `ζ ≠ 0` on `Re s > θ` ⟹ `ψ(n) = n + O(n^{θ+ε})`. -/
theorem psiThetaBound_of_zetaZeroFreeRight (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) :
    ZetaZeroFreeRight θ → PsiThetaBoundZeta θ := by
  intro hZ ε hε
  set e : ℝ := min (ε / 2) (1 / 4) with he
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he4 : e ≤ 1 / 4 := min_le_right _ _
  have he2 : 2 * e ≤ ε := by have := min_le_left (ε / 2) (1 / 4); linarith
  obtain ⟨B, hB0, hB⟩ := zl_smoothed_bound hθ hθ1 hZ he0 he4
  refine ⟨B + 2, fun n hn => ?_⟩
  have hpsi : psiN n = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := by
    unfold psiN; simp only [vonM_eq]
  rw [hpsi]
  set N : ℝ := (n : ℝ) with hNdef
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by linarith
  set ψ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k with hψ
  have hP1 : 1 ≤ N ^ (θ + ε) := Real.one_le_rpow hN1 (by linarith)
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    have : ψ = 0 := by simp [hψ]
    rw [this]; simp only [hNdef, Nat.cast_one, zero_sub, abs_neg, abs_one, Real.one_rpow, mul_one]
    linarith
  · have h2' : 2 ≤ n := h2
    have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast h2'
    set δ : ℝ := N ^ (θ - 1) with hδdef
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos hN0 _
    have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hδN : δ * N = N ^ θ := by
      rw [hδdef, ← Real.rpow_add_one hN0.ne']; ring_nf
    have hδe : δ ^ (-(2 * e)) ≤ N ^ e := by
      rw [hδdef, ← Real.rpow_mul hN0.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have hpow : N ^ (θ + e) * N ^ e ≤ N ^ (θ + ε) := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hθε : N ^ θ ≤ N ^ (θ + ε) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hNe : 0 ≤ N ^ (θ + e) := by positivity
    -- upper bound
    have hup := hB N δ hN1 hδ0 hδ1
    have hS1 : ψ ≤ ∑' k : ℕ, ArithmeticFunction.vonMangoldt k * vkW δ (k / N) := vk_psi_le_S hδ0 hn
    have hI1 := vk_I_le hδ0 hN1
    have hBe : B * N ^ (θ + e) * δ ^ (-(2 * e)) ≤ B * (N ^ (θ + e) * N ^ e) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδe hNe) hB0
    have hupper : ψ - N ≤ N ^ θ + B * (N ^ (θ + e) * N ^ e) := by
      have := (le_abs_self _).trans hup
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
    have hx'pow : x' ^ (θ + e) ≤ N ^ (θ + e) := Real.rpow_le_rpow (by linarith) hx'N (by linarith)
    have hBx : B * x' ^ (θ + e) * δ ^ (-(2 * e)) ≤ B * (N ^ (θ + e) * N ^ e) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hx'pow hδe (by positivity) hNe) hB0
    have hlower : N - ψ ≤ N ^ θ + 1 + B * (N ^ (θ + e) * N ^ e) := by
      have h3 := (abs_le.mp hlo).1
      linarith
    have hBB : B * (N ^ (θ + e) * N ^ e) ≤ B * N ^ (θ + ε) := mul_le_mul_of_nonneg_left hpow hB0
    rw [abs_le]
    constructor <;> nlinarith

/-- **The ζ ladder is an equivalence on `[1/2, 1]`.** -/
theorem zetaLadder_iff (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) :
    PsiThetaBoundZeta θ ↔ ZetaZeroFreeRight θ :=
  ⟨zetaZeroFreeRight_of_psiThetaBound θ hθ hθ1, psiThetaBound_of_zetaZeroFreeRight θ hθ hθ1⟩

/-! ### The scoreboard -/

/-- `Θ(ζ) = inf {θ ∈ [1/2, 1] : rung θ holds}`. -/
noncomputable def zetaLadderExp : ℝ :=
  sInf {θ : ℝ | 1 / 2 ≤ θ ∧ θ ≤ 1 ∧ PsiThetaBoundZeta θ}

theorem zetaLadderExp_le_one : zetaLadderExp ≤ 1 :=
  csInf_le ⟨1 / 2, fun _ h => h.1⟩ ⟨by norm_num, le_rfl, psiThetaBoundZeta_one⟩

theorem half_le_zetaLadderExp : 1 / 2 ≤ zetaLadderExp :=
  le_csInf ⟨1, by norm_num, le_rfl, psiThetaBoundZeta_one⟩ fun _ h => h.1

/-- RH ⟺ the bottom rung holds. -/
theorem riemannHypothesis_iff_psiThetaBoundZeta_half : RiemannHypothesis ↔ PsiThetaBoundZeta (1 / 2) :=
  riemannHypothesis_iff_zetaZeroFreeRight_half.trans
    (zetaLadder_iff (1 / 2) le_rfl (by norm_num)).symm

end AST.LEFM.RH
