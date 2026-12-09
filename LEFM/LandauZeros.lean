import AST.RHZeroRegionChar
import AST.LandauZeroFreeDisc
import AST.ZetaGrowthCont
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.NumberTheory.LSeries.Dirichlet


/-!
# AST.LEFM — Landau's lemma with zeros and the de la Vallée Poussin regions (Stage 2a)

* **Landau's lemma with zeros** (`landau_with_zeros`): `f` analytic on `|z − c| ≤ R`, `f(c) ≠ 0`, `|f| ≤ e^M |f(c)|`.
  The zeros in `|z − c| ≤ R/4` are extracted one at a time (`dslope`); the maximum modulus principle bounds the
  quotient and the number of zeros (`3^n ≤ e^M`, `lzGood_bound`), so the extraction stops. Then Landau's primitive,
  Borel–Carathéodory and the Cauchy estimate give `|f'/f(z) − Σ_ρ 1/(z − ρ)| ≤ 96 M / R` on `|z − c| ≤ R/8`.
* **On the line `Im s = t`** (`line_landau`, `generic_bounds`): the disc of radius `2/5` around `21/20 + it`, with
  `|f| ≤ G|t|` there and `1 ≤ Z |f(21/20 + it)|` (`Z = Σ n^{−21/20}`, from `L(s) · L(μ, s) = 1`). Every extracted zero
  has `Re ρ < 1 < σ`, so its term has the favourable sign; the zero `ρ = β + iγ` itself gives `−1/(σ − β)`.
* **`ζ`**: `shiftBound_exists`, `zeroBound_exists`, hence the region `Re ρ ≤ 1 − c / log |Im ρ|`
  (`zeroFreeRegion_exists`; with V23's `zeroFreeRegion_of_two_bounds`).
* **Every Dirichlet `L(s, χ)`**: growth by Abel summation (`χ ≠ 1`) or through `ζ` and the Euler factors (`χ = 1`,
  Mathlib's `LFunction_changeLevel`); `shiftBoundChi_exists` (all `χ`), `zeroBoundChi_exists`, and the region for
  `χ ≠ 1` (`zeroFreeRegionChi_exists`).

These prove the four open steps of `Blueprint/ZeroRegionBlueprint.lean` and the steps
`blueprint_zeroFreeRegion_exists`, `blueprint_zeroFreeRegionChi_exists` of `Blueprint/PNTErrorBlueprint.lean`.
They concern zeros near `Re s = 1`; they prove no rung `θ < 1` and nothing about RH.
-/

open Complex Metric Set Filter Topology

namespace AST.LEFM.RH

/-! ### Products over a list of points -/

/-- `P_L(z) = ∏_{u ∈ L} (z − u)`. -/
noncomputable def lzP (L : List ℂ) (z : ℂ) : ℂ := (L.map fun u => z - u).prod

/-- `S_L(z) = Σ_{u ∈ L} 1/(z − u)`. -/
noncomputable def lzS (L : List ℂ) (z : ℂ) : ℂ := (L.map fun u => 1 / (z - u)).sum

theorem lzP_nil (z : ℂ) : lzP [] z = 1 := by simp [lzP]
theorem lzP_cons (u : ℂ) (L : List ℂ) (z : ℂ) : lzP (u :: L) z = (z - u) * lzP L z := by simp [lzP]
theorem lzS_nil (z : ℂ) : lzS [] z = 0 := by simp [lzS]
theorem lzS_cons (u : ℂ) (L : List ℂ) (z : ℂ) : lzS (u :: L) z = 1 / (z - u) + lzS L z := by simp [lzS]

theorem lzP_eq_zero_iff (L : List ℂ) (z : ℂ) : lzP L z = 0 ↔ z ∈ L := by
  induction L with
  | nil => simp [lzP_nil]
  | cons u L ih =>
    rw [lzP_cons, mul_eq_zero, ih, sub_eq_zero, List.mem_cons]

theorem lzP_hasDerivAt (L : List ℂ) {z : ℂ} (h : z ∉ L) : HasDerivAt (lzP L) (lzP L z * lzS L z) z := by
  induction L with
  | nil =>
    have : lzP [] = fun _ => (1 : ℂ) := funext lzP_nil
    rw [this, lzS_nil, mul_zero]; exact hasDerivAt_const z 1
  | cons u L ih =>
    have hzu : z ≠ u := fun h' => h (h' ▸ List.mem_cons_self)
    have hzL : z ∉ L := fun h' => h (List.mem_cons_of_mem u h')
    have hf : lzP (u :: L) = fun w => (w - u) * lzP L w := funext (lzP_cons u L)
    rw [hf]
    have hd := ((hasDerivAt_id' z).sub_const u).mul (ih hzL)
    convert hd using 1
    simp only [lzS_cons]
    have : z - u ≠ 0 := sub_ne_zero.mpr hzu
    field_simp

theorem lzP_differentiable (L : List ℂ) : Differentiable ℂ (lzP L) := by
  induction L with
  | nil =>
    have : lzP [] = fun _ => (1 : ℂ) := funext lzP_nil
    rw [this]; exact differentiable_const 1
  | cons u L ih =>
    have hf : lzP (u :: L) = fun w => (w - u) * lzP L w := funext (lzP_cons u L)
    rw [hf]; exact (differentiable_id.sub_const u).mul ih

theorem lzP_norm_ge (L : List ℂ) (z : ℂ) {a : ℝ} (ha : 0 ≤ a) (h : ∀ u ∈ L, a ≤ ‖z - u‖) :
    a ^ L.length ≤ ‖lzP L z‖ := by
  induction L with
  | nil => simp [lzP_nil]
  | cons u L ih =>
    rw [lzP_cons, norm_mul, List.length_cons, pow_succ, mul_comm (a ^ L.length) a]
    exact mul_le_mul (h u List.mem_cons_self) (ih fun v hv => h v (List.mem_cons_of_mem u hv))
      (by positivity) (norm_nonneg _)

theorem lzP_norm_le (L : List ℂ) (z : ℂ) {b : ℝ} (h : ∀ u ∈ L, ‖z - u‖ ≤ b) :
    ‖lzP L z‖ ≤ b ^ L.length := by
  induction L with
  | nil => simp [lzP_nil]
  | cons u L ih =>
    rw [lzP_cons, norm_mul, List.length_cons, pow_succ, mul_comm (b ^ L.length) b]
    have h1 := h u List.mem_cons_self
    exact mul_le_mul h1 (ih fun v hv => h v (List.mem_cons_of_mem u hv)) (norm_nonneg _)
      ((norm_nonneg _).trans h1)

/-! ### Extracting the zeros near the centre -/

/-- `f = P_L g` on the closed disc, `g` analytic there with `g(c) ≠ 0`, every `u ∈ L` a zero of `f` in the
inner disc of radius `R/4`. -/
def LZGood (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (L : List ℂ) (g : ℂ → ℂ) : Prop :=
  (∀ u ∈ L, u ∈ closedBall c (R / 4) ∧ f u = 0) ∧ AnalyticOnNhd ℂ g (closedBall c R) ∧ g c ≠ 0 ∧
    ∀ z ∈ closedBall c R, f z = lzP L z * g z

theorem lzGood_nil {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    LZGood f c R [] f :=
  ⟨by simp, hf, hc, fun z _ => by rw [lzP_nil, one_mul]⟩

theorem lzGood_cons {f : ℂ → ℂ} {c : ℂ} {R : ℝ} {L : List ℂ} {g : ℂ → ℂ} (hG : LZGood f c R L g)
    {u : ℂ} (hu : u ∈ closedBall c (R / 4)) (hgu : g u = 0) (hR : 0 < R) :
    LZGood f c R (u :: L) (dslope g u) := by
  obtain ⟨hL, hg, hgc, hfac⟩ := hG
  have hR4 : closedBall c (R / 4) ⊆ closedBall c R := closedBall_subset_closedBall (by linarith)
  have hid : ∀ z, g z = (z - u) * dslope g u z := by
    intro z
    have := sub_smul_dslope g u z
    rw [smul_eq_mul, hgu, sub_zero] at this
    exact this.symm
  refine ⟨?_, fun z hz => (hg z hz).dslope u, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨hu, by rw [hfac v (hR4 hu), hgu, mul_zero]⟩
    · exact hL v hv
  · intro h0
    apply hgc
    rw [hid c, h0, mul_zero]
  · intro z hz
    rw [hfac z hz, hid z, lzP_cons]; ring

/-- The bound for `g`, from the maximum modulus principle on the disc of radius `R`. -/
theorem lzGood_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} {L : List ℂ} {g : ℂ → ℂ} (hR : 0 < R)
    (hb : ∀ z ∈ closedBall c R, ‖f z‖ ≤ Real.exp M * ‖f c‖) (hG : LZGood f c R L g) :
    ∀ z ∈ closedBall c R, ‖g z‖ * 3 ^ L.length ≤ Real.exp M * ‖g c‖ := by
  obtain ⟨hL, hg, hgc, hfac⟩ := hG
  set n := L.length
  have hR4 : (0 : ℝ) ≤ R / 4 := by linarith
  have hfc : ‖f c‖ ≤ (R / 4) ^ n * ‖g c‖ := by
    rw [hfac c (mem_closedBall_self hR.le), norm_mul]
    refine mul_le_mul_of_nonneg_right (lzP_norm_le L c fun u hu => ?_) (norm_nonneg _)
    have := (hL u hu).1; rw [mem_closedBall, dist_comm, dist_eq_norm] at this; exact this
  have hsph : ∀ z ∈ sphere c R, ‖g z‖ * (3 * (R / 4)) ^ n ≤ Real.exp M * ‖f c‖ := by
    intro z hz
    have hzR : ‖z - c‖ = R := by rw [mem_sphere, dist_eq_norm] at hz; exact hz
    have hP : (3 * (R / 4)) ^ n ≤ ‖lzP L z‖ := by
      refine lzP_norm_ge L z (by positivity) fun u hu => ?_
      have hu' := (hL u hu).1
      rw [mem_closedBall, dist_eq_norm] at hu'
      have := norm_sub_norm_le (z - c) (u - c)
      rw [show z - c - (u - c) = z - u by ring] at this
      linarith
    have hfz := hb z (sphere_subset_closedBall hz)
    rw [hfac z (sphere_subset_closedBall hz), norm_mul] at hfz
    calc ‖g z‖ * (3 * (R / 4)) ^ n ≤ ‖g z‖ * ‖lzP L z‖ :=
          mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖lzP L z‖ * ‖g z‖ := mul_comm _ _
      _ ≤ _ := hfz
  have hdc : DiffContOnCl ℂ g (ball c R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hR.ne']
    exact fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  intro z hz
  have hpos : 0 < (3 * (R / 4)) ^ n := by positivity
  have hmax : ‖g z‖ ≤ Real.exp M * ‖f c‖ / (3 * (R / 4)) ^ n := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (fun w hw => ?_)
      (by rw [closure_ball c hR.ne']; exact hz)
    rw [frontier_ball c hR.ne'] at hw
    rw [le_div_iff₀ hpos]; exact hsph w hw
  rw [le_div_iff₀ hpos] at hmax
  have h3 : (3 * (R / 4)) ^ n = 3 ^ n * (R / 4) ^ n := mul_pow _ _ _
  rw [h3] at hmax
  have hE : 0 ≤ Real.exp M := (Real.exp_pos M).le
  have hR4n : 0 < (R / 4) ^ n := by positivity
  have := mul_le_mul_of_nonneg_left hfc hE
  have key : ‖g z‖ * 3 ^ n * (R / 4) ^ n ≤ Real.exp M * ‖g c‖ * (R / 4) ^ n := by nlinarith
  exact le_of_mul_le_mul_right key hR4n

/-- **Landau's lemma with zeros.** Let `f` be analytic on `|z − c| ≤ R` with `f(c) ≠ 0` and
`|f(z)| ≤ e^M |f(c)|` there. Then the zeros of `f` in `|z − c| ≤ R/4` form a finite list `L` (with multiplicity), and
`|f'/f(z) − Σ_{u ∈ L} 1/(z − u)| ≤ 96 M / R` on `|z − c| ≤ R/8`. -/
theorem landau_with_zeros (f : ℂ → ℂ) (c : ℂ) (R M : ℝ) (hR : 0 < R) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    (hb : ∀ z ∈ closedBall c R, ‖f z‖ ≤ Real.exp M * ‖f c‖) :
    ∃ L : List ℂ, (∀ u ∈ L, u ∈ closedBall c (R / 4) ∧ f u = 0) ∧
      (∀ u ∈ closedBall c (R / 4), f u = 0 → u ∈ L) ∧
      ∀ z ∈ closedBall c (R / 8), f z ≠ 0 → ‖deriv f z / f z - lzS L z‖ ≤ 96 * M / R := by
  classical
  set P : ℕ → Prop := fun n => ∃ L : List ℂ, ∃ g : ℂ → ℂ, L.length = n ∧ LZGood f c R L g with hPdef
  set N0 : ℕ := ⌊M / Real.log 3⌋₊ with hN0
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hbound : ∀ n, P n → n ≤ N0 := by
    rintro n ⟨L, g, hlen, hG⟩
    have h := lzGood_bound hR hb hG c (mem_closedBall_self hR.le)
    have hgc : 0 < ‖g c‖ := norm_pos_iff.mpr hG.2.2.1
    rw [hlen] at h
    have h3 : (3 : ℝ) ^ n ≤ Real.exp M := by
      rw [mul_comm] at h; exact le_of_mul_le_mul_right (by linarith) hgc
    have hl : (n : ℝ) * Real.log 3 ≤ M := by
      have := Real.log_le_log (by positivity) h3
      rwa [Real.log_pow, Real.log_exp] at this
    exact Nat.le_floor ((le_div_iff₀ hlog3).mpr hl)
  have hP0 : P 0 := ⟨[], f, rfl, lzGood_nil hf hc⟩
  set n0 := Nat.findGreatest P N0 with hn0
  have hPn0 : P n0 := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hnot : ¬ P (n0 + 1) := by
    by_cases h : n0 + 1 ≤ N0
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h
    · intro hp; exact h (hbound _ hp)
  obtain ⟨L, g, hlen, hG⟩ := hPn0
  have hgnz : ∀ u ∈ closedBall c (R / 4), g u ≠ 0 := by
    intro u hu h0
    exact hnot ⟨u :: L, dslope g u, by simp [hlen], lzGood_cons hG hu h0 hR⟩
  obtain ⟨hL, hg, hgc, hfac⟩ := hG
  have hR4sub : closedBall c (R / 4) ⊆ closedBall c R := closedBall_subset_closedBall (by linarith)
  have hgb : ∀ z ∈ closedBall c (R / 4), ‖g z‖ ≤ Real.exp M * ‖g c‖ := by
    intro z hz
    have h := lzGood_bound hR hb ⟨hL, hg, hgc, hfac⟩ z (hR4sub hz)
    have h1 : (1 : ℝ) ≤ 3 ^ L.length := one_le_pow₀ (by norm_num)
    nlinarith [norm_nonneg (g z)]
  refine ⟨L, hL, ?_, ?_⟩
  · intro u hu hfu
    rw [hfac u (hR4sub hu)] at hfu
    rcases mul_eq_zero.mp hfu with h | h
    · exact (lzP_eq_zero_iff L u).mp h
    · exact absurd h (hgnz u hu)
  intro z hz hfz
  have hR4 : 0 < R / 4 := by linarith
  obtain ⟨Lp, hL0, hLd, hLre⟩ :=
    landau_log_primitive g c (R / 4) M hR4 (hg.mono hR4sub) hgnz hgb
  -- Borel–Carathéodory for `w ↦ Lp (c + w)`
  have hBC : ∀ w : ℂ, ‖w‖ < R / 4 → ‖Lp (c + w)‖ ≤ 2 * M * ‖w‖ / (R / 4 - ‖w‖) := by
    intro w hw
    have hmem : ∀ v : ℂ, v ∈ ball (0 : ℂ) (R / 4) → c + v ∈ ball c (R / 4) := by
      intro v hv
      have : ‖v‖ < R / 4 := by simpa using hv
      simpa [dist_eq_norm] using this
    have hdiff : DifferentiableOn ℂ (fun v : ℂ => Lp (c + v)) (ball (0 : ℂ) (R / 4)) := by
      intro v hv
      exact ((hLd (c + v) (hmem v hv)).comp_const_add c v).differentiableAt.differentiableWithinAt
    have hmaps : Set.MapsTo (fun v : ℂ => Lp (c + v)) (ball (0 : ℂ) (R / 4)) {z : ℂ | z.re ≤ M} := by
      intro v hv
      exact hLre (c + v) (hmem v hv)
    have h0 : (fun v : ℂ => Lp (c + v)) 0 = 0 := by simp [hL0]
    have hwb : w ∈ ball (0 : ℂ) (R / 4) := by simpa using hw
    exact Complex.borelCaratheodory_zero hM hdiff hmaps hR4 hwb h0
  have hzc : ‖z - c‖ ≤ R / 8 := by rw [mem_closedBall, dist_eq_norm] at hz; exact hz
  have hρ : (0 : ℝ) < R / 16 := by linarith
  have hzball : z ∈ ball c (R / 4) := by rw [mem_ball, dist_eq_norm]; linarith
  have hcl : closedBall z (R / 16) ⊆ ball c (R / 4) := by
    intro w hw
    have hw' : dist w z ≤ R / 16 := hw
    show dist w c < R / 4
    have := dist_triangle w z c
    rw [dist_eq_norm z c] at this
    linarith
  have hdiffL : DifferentiableOn ℂ Lp (ball c (R / 4)) :=
    fun w hw => (hLd w hw).differentiableAt.differentiableWithinAt
  have hcont : DiffContOnCl ℂ Lp (ball z (R / 16)) := hdiffL.diffContOnCl_ball hcl
  have hsphere : ∀ w ∈ sphere z (R / 16), ‖Lp w‖ ≤ 6 * M := by
    intro w hw
    have hwz : dist w z = R / 16 := hw
    have hx : ‖w - c‖ ≤ 3 * R / 16 := by
      have := dist_triangle w z c
      rw [dist_eq_norm w c, dist_eq_norm z c] at this
      linarith
    have hwR : ‖w - c‖ < R / 4 := by linarith
    have h1 := hBC (w - c) hwR
    rw [show c + (w - c) = w by ring] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - c)]
  have hcauchy : ‖deriv Lp z‖ ≤ 6 * M / (R / 16) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hcont hsphere
  have hderiv : deriv Lp z = deriv g z / g z := (hLd z hzball).deriv
  rw [hderiv] at hcauchy
  have hgz : ‖deriv g z / g z‖ ≤ 96 * M / R := by
    refine hcauchy.trans (le_of_eq ?_)
    field_simp; ring
  -- `f'/f = S_L + g'/g`
  have hzR : z ∈ ball c R := by rw [mem_ball, dist_eq_norm]; linarith
  have hfz' : f z = lzP L z * g z := hfac z (ball_subset_closedBall hzR)
  have hPz : lzP L z ≠ 0 := fun h => hfz (by rw [hfz', h, zero_mul])
  have hzL : z ∉ L := fun h => hPz ((lzP_eq_zero_iff L z).mpr h)
  have hgz0 : g z ≠ 0 := fun h => hfz (by rw [hfz', h, mul_zero])
  have hev : f =ᶠ[𝓝 z] fun w => lzP L w * g w := by
    filter_upwards [isOpen_ball.mem_nhds hzR] with w hw using hfac w (ball_subset_closedBall hw)
  have hgd : HasDerivAt g (deriv g z) z :=
    (hg z (ball_subset_closedBall hzR)).differentiableAt.hasDerivAt
  have hD : HasDerivAt f (lzP L z * lzS L z * g z + lzP L z * deriv g z) z :=
    ((lzP_hasDerivAt L hzL).mul hgd).congr_of_eventuallyEq hev
  rw [hD.deriv, hfz']
  have heq : (lzP L z * lzS L z * g z + lzP L z * deriv g z) / (lzP L z * g z) - lzS L z =
      deriv g z / g z := by
    field_simp; ring
  rw [heq]
  exact hgz

/-! ### On the line `Im s = t`: the disc around `21/20 + it` -/

local notation "vmC" => (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))

/-- The centre `21/20 + it`. -/
noncomputable def lzc0 (t : ℝ) : ℂ := ((21 / 20 : ℝ) : ℂ) + (t : ℂ) * I

theorem lz_disc_geom {t : ℝ} (ht : 2 ≤ |t|) {z : ℂ} (hz : z ∈ closedBall (lzc0 t) (2 / 5)) :
    1 / 2 < z.re ∧ z ≠ 1 ∧ ‖z‖ ≤ 2 * |t| ∧ 8 / 5 ≤ ‖z - 1‖ := by
  have hzc : ‖z - lzc0 t‖ ≤ 2 / 5 := by rw [mem_closedBall, dist_eq_norm] at hz; exact hz
  have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - lzc0 t)).trans hzc))
  have him := (abs_le.mp ((Complex.abs_im_le_norm (z - lzc0 t)).trans hzc))
  have hcre : (z - lzc0 t).re = z.re - 21 / 20 := by simp [lzc0]
  have hcim : (z - lzc0 t).im = z.im - t := by simp [lzc0]
  rw [hcre] at hre; rw [hcim] at him
  have hzre : 1 / 2 < z.re := by linarith [hre.1]
  have h2 : |z.im - t| ≤ 2 / 5 := abs_le.mpr ⟨him.1, him.2⟩
  have himz : 8 / 5 ≤ |z.im| := by
    have := abs_sub_abs_le_abs_sub t z.im
    rw [abs_sub_comm] at this
    linarith
  have hz1 : z ≠ 1 := by
    intro h; rw [h, Complex.one_im, abs_zero] at himz; linarith
  have hz1n : 8 / 5 ≤ ‖z - 1‖ := by
    have := Complex.abs_im_le_norm (z - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith
  have hzn : ‖z‖ ≤ 2 * |t| := by
    have := Complex.norm_le_abs_re_add_abs_im z
    have h1 : |z.re| ≤ 29 / 20 := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have h3 : |z.im| ≤ |t| + 2 / 5 := by
      have := abs_sub_abs_le_abs_sub z.im t
      linarith
    linarith
  exact ⟨hzre, hz1, hzn, hz1n⟩

/-- `Z = Σ n^{−21/20}`. -/
noncomputable def lzZ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) ((21 / 20 : ℝ) : ℂ) n‖

theorem norm_LSeries_le_lzZ {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : s.re = 21 / 20) :
    ‖LSeries f s‖ ≤ lzZ := by
  have h1 : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) ((21 / 20 : ℝ) : ℂ) := by
    have := LSeriesSummable_one_iff.mpr (show 1 < (((21 / 20 : ℝ) : ℂ)).re by simp; norm_num)
    exact this
  have hb : ∀ n, ‖LSeries.term f s n‖ ≤ ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) ((21 / 20 : ℝ) : ℂ) n‖ := by
    intro n
    have e : ‖LSeries.term f s n‖ = ‖LSeries.term f ((21 / 20 : ℝ) : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, hs, Complex.ofReal_re]
    rw [e]
    exact LSeries.norm_term_le _ (by rw [norm_one]; exact hf n)
  have h2 : Summable (fun n => ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) ((21 / 20 : ℝ) : ℂ) n‖) :=
    summable_norm_iff.mpr h1
  have hsum : Summable (fun n => ‖LSeries.term f s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb h2
  unfold LSeries lzZ
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hb h2)

theorem one_le_of_mul_eq_one {a b : ℂ} (h : a * b = 1) (hb : ‖b‖ ≤ lzZ) : 1 ≤ lzZ * ‖a‖ := by
  have hn : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, h, norm_one]
  calc (1 : ℝ) = ‖a‖ * ‖b‖ := hn.symm
    _ ≤ ‖a‖ * lzZ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = lzZ * ‖a‖ := mul_comm _ _

theorem zeta_lower (t : ℝ) : 1 ≤ lzZ * ‖riemannZeta (lzc0 t)‖ := by
  have hs : 1 < (lzc0 t).re := by simp [lzc0]; norm_num
  have h1 := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h1
  refine one_le_of_mul_eq_one h1 (norm_LSeries_le_lzZ (fun n => ?_) (by simp [lzc0]))
  have := ArithmeticFunction.abs_moebius_le_one (n := n)
  rw [Complex.norm_intCast]; exact_mod_cast this

theorem lzZ_pos : 0 < lzZ := by
  have h := zeta_lower 0
  have h0 : 0 ≤ lzZ := tsum_nonneg fun n => norm_nonneg _
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul] at h; linarith
  · exact h0

/-- **Landau's lemma on the line `Im s = t`**, for any `f` holomorphic off `1` with `|f| ≤ G|t|` on the disc of radius
`2/5` around `21/20 + it` and `1 ≤ Z |f(21/20 + it)|`. -/
theorem line_landau (f : ℂ → ℂ) {G : ℝ} (hG : 1 ≤ G) (hd : ∀ z : ℂ, z ≠ 1 → DifferentiableAt ℂ f z)
    {t : ℝ} (ht : 2 ≤ |t|) (hgrow : ∀ z ∈ closedBall (lzc0 t) (2 / 5), ‖f z‖ ≤ G * |t|)
    (hlow : 1 ≤ lzZ * ‖f (lzc0 t)‖) :
    ∃ L : List ℂ, (∀ u ∈ L, f u = 0 ∧ u ≠ 1) ∧
      (∀ u ∈ closedBall (lzc0 t) (1 / 10), f u = 0 → u ∈ L) ∧
      ∀ σ : ℝ, 1 < σ → σ ≤ 11 / 10 → f ((σ : ℂ) + (t : ℂ) * I) ≠ 0 →
        -(deriv f ((σ : ℂ) + (t : ℂ) * I) / f ((σ : ℂ) + (t : ℂ) * I)).re ≤
          240 * (Real.log (G * lzZ) + 1 + Real.log |t|) - (lzS L ((σ : ℂ) + (t : ℂ) * I)).re := by
  set c := lzc0 t with hcdef
  have hS := lzZ_pos
  have htp : 0 < |t| := by linarith
  have hcmem : c ∈ closedBall c (2 / 5) := mem_closedBall_self (by norm_num)
  have hcb := hgrow c hcmem
  have hprod1 : 1 ≤ G * lzZ * |t| := by
    calc (1 : ℝ) ≤ lzZ * ‖f c‖ := hlow
      _ ≤ lzZ * (G * |t|) := mul_le_mul_of_nonneg_left hcb hS.le
      _ = G * lzZ * |t| := by ring
  set M : ℝ := Real.log (G * lzZ * |t|) + 1 with hMdef
  have hM : 0 < M := by have := Real.log_nonneg hprod1; linarith
  have hexpM : Real.exp M = Real.exp 1 * (G * lzZ * |t|) := by
    rw [hMdef, Real.exp_add, Real.exp_log (by linarith), mul_comm]
  have hanal : AnalyticOnNhd ℂ f (closedBall c (2 / 5)) := by
    have h : AnalyticOnNhd ℂ f {z : ℂ | z ≠ 1} :=
      DifferentiableOn.analyticOnNhd (fun z hz => (hd z hz).differentiableWithinAt) isOpen_ne
    exact h.mono fun z hz => (lz_disc_geom ht hz).2.1
  have hc0 : f c ≠ 0 := by
    intro h; rw [h, norm_zero, mul_zero] at hlow; linarith
  have hb : ∀ z ∈ closedBall c (2 / 5), ‖f z‖ ≤ Real.exp M * ‖f c‖ := by
    intro z hz
    have h1 := hgrow z hz
    rw [hexpM]
    have h2 : G * |t| ≤ G * |t| * (lzZ * ‖f c‖) := le_mul_of_one_le_right (by positivity) hlow
    have he : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : G * |t| * (lzZ * ‖f c‖) ≤ Real.exp 1 * (G * lzZ * |t|) * ‖f c‖ := by
      have : 0 ≤ G * |t| * (lzZ * ‖f c‖) := by positivity
      nlinarith
    linarith
  obtain ⟨L, hL, hall, hbd⟩ := landau_with_zeros f c (2 / 5) M (by norm_num) hM hanal hc0 hb
  refine ⟨L, fun u hu => ⟨(hL u hu).2, ?_⟩, fun u hu h0 => hall u (by norm_num at hu ⊢; exact hu) h0, ?_⟩
  · have hu' := (hL u hu).1
    exact (lz_disc_geom ht (closedBall_subset_closedBall (by norm_num) hu')).2.1
  intro σ hσ1 hσ2 hz0
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I with hzdef
  have hzc : z ∈ closedBall c (2 / 5 / 8) := by
    rw [mem_closedBall, dist_eq_norm]
    have : z - c = ((σ - 21 / 20 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hzdef, hcdef, lzc0]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h := hbd z hzc hz0
  have hre1 := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re] at hre1
  have hlo := (abs_le.mp hre1).1
  have hMle : M = Real.log (G * lzZ) + 1 + Real.log |t| := by
    rw [hMdef, Real.log_mul (by positivity) htp.ne']; ring
  have h96 : 96 * M / (2 / 5) = 240 * M := by ring
  rw [h96, hMle] at hlo
  linarith

theorem lzS_re_nonneg (L : List ℂ) (z : ℂ) (h : ∀ u ∈ L, u.re < z.re) : 0 ≤ (lzS L z).re := by
  induction L with
  | nil => simp [lzS_nil]
  | cons u L ih =>
    rw [lzS_cons, Complex.add_re]
    have h1 : 0 ≤ (1 / (z - u)).re := by
      rw [one_div, Complex.inv_re]
      have := h u List.mem_cons_self
      exact div_nonneg (by rw [Complex.sub_re]; linarith) (Complex.normSq_nonneg _)
    linarith [ih fun v hv => h v (List.mem_cons_of_mem u hv)]

theorem lzS_re_ge_mem (L : List ℂ) (z : ℂ) (h : ∀ u ∈ L, u.re < z.re) {v : ℂ} (hv : v ∈ L) :
    (1 / (z - v)).re ≤ (lzS L z).re := by
  induction L with
  | nil => simp at hv
  | cons u L ih =>
    rw [lzS_cons, Complex.add_re]
    have h1 : 0 ≤ (1 / (z - u)).re := by
      rw [one_div, Complex.inv_re]
      have := h u List.mem_cons_self
      exact div_nonneg (by rw [Complex.sub_re]; linarith) (Complex.normSq_nonneg _)
    have hrest : ∀ w ∈ L, w.re < z.re := fun w hw => h w (List.mem_cons_of_mem u hw)
    rcases List.mem_cons.mp hv with rfl | hv
    · linarith [lzS_re_nonneg L z hrest]
    · linarith [ih hrest hv]

/-- `Re F(s) = Re(−ζ'/ζ)(s)` for `Re s > 1`. -/
theorem reLD_eq_neg_logDeriv' {s : ℂ} (hs : 1 < s.re) :
    ReLD s = -((deriv riemannZeta s / riemannZeta s).re) := by
  unfold ReLD
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div, Complex.neg_re]

/-- `Re F(σ + it) ≤ F(σ)`. -/
theorem reLD_le_reLD_re {s : ℂ} (hs : 1 < s.re) : ReLD s ≤ ReLD (s.re : ℂ) := by
  have hA := summable_vonMangoldt_re hs
  have hB := summable_vonMangoldt_re (s := (s.re : ℂ)) (by rw [Complex.ofReal_re]; exact hs)
  refine hasSum_le (fun n => ?_) hA hB
  have h1 := (Complex.re_le_norm (LSeries.term vmC s n))
  have h2 : ‖LSeries.term vmC s n‖ = ‖LSeries.term vmC (s.re : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq, Complex.ofReal_re]
  obtain ⟨him, hre⟩ := term_vonMangoldt_real s.re n
  have h3 : ‖LSeries.term vmC (s.re : ℂ) n‖ = (LSeries.term vmC (s.re : ℂ) n).re := by
    rw [← Complex.re_add_im (LSeries.term vmC (s.re : ℂ) n), him]
    simp [abs_of_nonneg hre]
  linarith

/-- `K = Σ (n+1)^{−3/2}`, the constant of the growth bound. -/
noncomputable def lzK : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)

theorem lzK_nonneg : 0 ≤ lzK := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _

theorem log_ge_of_two_le {t : ℝ} (ht : 2 ≤ |t|) : Real.log 2 ≤ Real.log |t| :=
  Real.log_le_log (by norm_num) ht

/-- A constant `a ≥ 0` is at most `(a / log 2) log |t|` for `|t| ≥ 2`. -/
theorem const_le_log {a t : ℝ} (ha : 0 ≤ a) (ht : 2 ≤ |t|) : a ≤ a / Real.log 2 * Real.log |t| := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := log_ge_of_two_le ht
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  exact mul_le_mul_of_nonneg_left h ha


/-- **The shift bound and Landau's bound, generic form.** `Rf` is the real part of `−f'/f` on `Re s > 1`, bounded by
`A1` on `Re s ≥ 11/10`; the zeros of `f` off `1` have `Re < 1`. -/
theorem generic_bounds (f : ℂ → ℂ) (Rf : ℂ → ℝ) {G A1 : ℝ} (hG : 1 ≤ G)
    (hd : ∀ z : ℂ, z ≠ 1 → DifferentiableAt ℂ f z)
    (hgrow : ∀ t : ℝ, 2 ≤ |t| → ∀ z ∈ closedBall (lzc0 t) (2 / 5), ‖f z‖ ≤ G * |t|)
    (hlow : ∀ t : ℝ, 1 ≤ lzZ * ‖f (lzc0 t)‖)
    (hR : ∀ s : ℂ, 1 < s.re → Rf s = -((deriv f s / f s).re))
    (hRup : ∀ σ t : ℝ, 11 / 10 ≤ σ → Rf ((σ : ℂ) + (t : ℂ) * I) ≤ A1)
    (hnz : ∀ s : ℂ, 1 < s.re → f s ≠ 0)
    (hzero : ∀ u : ℂ, f u = 0 → u ≠ 1 → u.re < 1) :
    (∃ B : ℝ, ∀ σ t : ℝ, 1 < σ → σ ≤ 2 → 2 ≤ |t| → Rf ((σ : ℂ) + (t : ℂ) * I) ≤ B * Real.log |t|) ∧
    (∃ D : ℝ, ∀ ρ : ℂ, f ρ = 0 → 2 ≤ |ρ.im| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Rf ((σ : ℂ) + (ρ.im : ℂ) * I) ≤ D * Real.log |ρ.im| - 1 / (σ - ρ.re)) := by
  set a1 : ℝ := 240 * (|Real.log (G * lzZ)| + 1) with ha1
  set a2 : ℝ := |A1| with ha2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab := le_abs_self (Real.log (G * lzZ))
  have hA1 := le_abs_self A1
  have ha1p : 0 ≤ a1 := by positivity
  have ha2p : 0 ≤ a2 := abs_nonneg _
  constructor
  · refine ⟨(a1 + a2) / Real.log 2 + 240, fun σ t hσ1 hσ2 ht => ?_⟩
    have hlt : 0 ≤ Real.log |t| := le_trans hl2.le (log_ge_of_two_le ht)
    have hc := const_le_log (show 0 ≤ a1 + a2 by positivity) ht
    have hsplit : ((a1 + a2) / Real.log 2 + 240) * Real.log |t| =
        (a1 + a2) / Real.log 2 * Real.log |t| + 240 * Real.log |t| := by ring
    rw [hsplit]
    have hzre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    by_cases hσ : σ ≤ 11 / 10
    · obtain ⟨L, hL, -, hbd⟩ := line_landau f hG hd ht (hgrow t ht) (hlow t)
      have hz0 : f ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := hnz _ (by rw [hzre]; exact hσ1)
      have h := hbd σ hσ1 hσ hz0
      rw [← hR _ (by rw [hzre]; exact hσ1)] at h
      have hS : 0 ≤ (lzS L ((σ : ℂ) + (t : ℂ) * I)).re := by
        refine lzS_re_nonneg L _ fun u hu => ?_
        rw [hzre]; linarith [hzero u (hL u hu).1 (hL u hu).2]
      nlinarith
    · push Not at hσ
      have h1 := hRup σ t hσ.le
      nlinarith
  · refine ⟨(a1 + a2 + 30) / Real.log 2 + 240, fun ρ hρ hγ σ hσ1 hσ2 => ?_⟩
    set t : ℝ := ρ.im with htdef
    have hlt : 0 ≤ Real.log |t| := le_trans hl2.le (log_ge_of_two_le hγ)
    have hc := const_le_log (show 0 ≤ a1 + a2 + 30 by positivity) hγ
    have hsplit : ((a1 + a2 + 30) / Real.log 2 + 240) * Real.log |t| =
        (a1 + a2 + 30) / Real.log 2 * Real.log |t| + 240 * Real.log |t| := by ring
    rw [hsplit]
    have hρ1 : ρ ≠ 1 := by
      intro h
      have h0 : t = 0 := by rw [htdef, h, Complex.one_im]
      rw [h0, abs_zero] at hγ; linarith
    have hβ : ρ.re < 1 := hzero ρ hρ hρ1
    have hσβ : 0 < σ - ρ.re := by linarith
    set z : ℂ := (σ : ℂ) + (t : ℂ) * I with hzdef
    have hzre : z.re = σ := by simp [hzdef]
    by_cases hσ : σ ≤ 11 / 10
    · obtain ⟨L, hL, hall, hbd⟩ := line_landau f hG hd hγ (hgrow t hγ) (hlow t)
      have hz0 : f z ≠ 0 := hnz _ (by rw [hzre]; exact hσ1)
      have h := hbd σ hσ1 hσ hz0
      rw [← hR _ (by rw [hzre]; exact hσ1)] at h
      have hlt' : ∀ u ∈ L, u.re < z.re := by
        intro u hu; rw [hzre]; linarith [hzero u (hL u hu).1 (hL u hu).2]
      by_cases hnear : 19 / 20 ≤ ρ.re
      · have hmem : ρ ∈ closedBall (lzc0 t) (1 / 10) := by
          rw [mem_closedBall, dist_eq_norm]
          have : ρ - lzc0 t = ((ρ.re - 21 / 20 : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [htdef, lzc0]
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        have hρL := hall ρ hmem hρ
        have hge := lzS_re_ge_mem L z hlt' hρL
        have hval : (1 / (z - ρ)).re = 1 / (σ - ρ.re) := by
          have : z - ρ = ((σ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hzdef, htdef]
          rw [this, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
        rw [hval] at hge
        nlinarith
      · push Not at hnear
        have hS := lzS_re_nonneg L z hlt'
        have hinv : 1 / (σ - ρ.re) ≤ 20 := by
          rw [div_le_iff₀ hσβ]; linarith
        nlinarith
    · push Not at hσ
      have h1 := hRup σ t hσ.le
      have hinv : 1 / (σ - ρ.re) ≤ 10 := by
        rw [div_le_iff₀ hσβ]; linarith
      nlinarith

/-! ### `ζ` -/

theorem zeta_grow {t : ℝ} (ht : 2 ≤ |t|) {z : ℂ} (hz : z ∈ closedBall (lzc0 t) (2 / 5)) :
    ‖riemannZeta z‖ ≤ (1 + 2 * lzK) * |t| := by
  obtain ⟨hzre, hz1, hzn, hz1n⟩ := lz_disc_geom ht hz
  have hζ := riemannZeta_norm_le hzre hz1
  have hinv : 1 / ‖z - 1‖ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hK := lzK_nonneg
  have htp : 0 ≤ |t| := abs_nonneg t
  calc ‖riemannZeta z‖ ≤ 1 / ‖z - 1‖ + ‖z‖ * lzK := hζ
    _ ≤ 1 + 2 * |t| * lzK := by nlinarith
    _ ≤ (1 + 2 * lzK) * |t| := by nlinarith

theorem zeta_bounds :
    (∃ B : ℝ, ShiftBound B) ∧ (∃ D : ℝ, ZeroBound D) := by
  have hb := generic_bounds riemannZeta ReLD (G := 1 + 2 * lzK) (A1 := ReLD ((11 / 10 : ℝ) : ℂ))
    (by have := lzK_nonneg; linarith) (fun z hz => differentiableAt_riemannZeta hz)
    (fun t ht z hz => zeta_grow ht hz) zeta_lower (fun s hs => reLD_eq_neg_logDeriv' hs)
    (fun σ t hσ => by
      have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      have h1 := reLD_le_reLD_re (s := (σ : ℂ) + (t : ℂ) * I) (by rw [hre]; linarith)
      rw [hre] at h1
      exact h1.trans (reLD_antitone (by norm_num) hσ))
    (fun s hs => riemannZeta_ne_zero_of_one_lt_re hs)
    (fun u hu _ => by
      by_contra h'; push Not at h'; exact riemannZeta_ne_zero_of_one_le_re h' hu)
  exact ⟨by obtain ⟨B, hB⟩ := hb.1; exact ⟨B, hB⟩, by obtain ⟨D, hD⟩ := hb.2; exact ⟨D, hD⟩⟩

/-- **The shift bound for `ζ`, proved.** -/
theorem shiftBound_exists : ∃ B : ℝ, ShiftBound B := zeta_bounds.1

/-- **Landau's bound at a zero of `ζ`, proved.** -/
theorem zeroBound_exists : ∃ D : ℝ, ZeroBound D := zeta_bounds.2

/-- **The de la Vallée Poussin region for `ζ`, proved**: `Re ρ ≤ 1 − c / log |Im ρ|` for every zero with
`|Im ρ| ≥ 2`. -/
theorem zeroFreeRegion_exists : ∃ c : ℝ, 0 < c ∧ ZeroFreeRegion c := by
  obtain ⟨B, hB⟩ := shiftBound_exists
  obtain ⟨D, hD⟩ := zeroBound_exists
  exact zeroFreeRegion_of_two_bounds hB hD

/-! ### Dirichlet `L`-functions -/

section LFun

variable {N : ℕ} [NeZero N]

/-- `Q(n) = Σ_{1 ≤ m ≤ n} χ(m)`. -/
noncomputable def lzcQ (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := ∑ k ∈ Finset.range n, χ ((k + 1 : ℕ) : ZMod N)

theorem lzcQ_succ (χ : DirichletCharacter ℂ N) (n : ℕ) :
    lzcQ χ (n + 1) = lzcQ χ n + χ ((n + 1 : ℕ) : ZMod N) := Finset.sum_range_succ _ _

theorem lzc_period_sum (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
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

theorem lzcQ_add (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) : lzcQ χ (n + N) = lzcQ χ n := by
  unfold lzcQ
  rw [Finset.sum_range_add]
  have := lzc_period_sum χ hχ n
  simp only [add_assoc] at this ⊢
  rw [this, add_zero]

theorem lzcQ_norm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) : ‖lzcQ χ n‖ ≤ N := by
  have hper : ∀ q r : ℕ, lzcQ χ (r + q * N) = lzcQ χ r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← add_assoc, lzcQ_add χ hχ, ih]
  have hsmall : ∀ r : ℕ, r ≤ N → ‖lzcQ χ r‖ ≤ N := by
    intro r hr
    unfold lzcQ
    calc ‖∑ k ∈ Finset.range r, χ ((k + 1 : ℕ) : ZMod N)‖
        ≤ ∑ k ∈ Finset.range r, ‖χ ((k + 1 : ℕ) : ZMod N)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
      _ = r := by simp
      _ ≤ N := by exact_mod_cast hr
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [← Nat.mod_add_div' n N, hper]
  exact hsmall _ (Nat.mod_lt n hN).le

/-- `f_m(s) = m^{-s}` for the real `m`. -/
noncomputable def lzcF (m : ℕ) (s : ℂ) : ℂ := (((m : ℕ) : ℝ) : ℂ) ^ (-s)

/-- **Abel summation**, finite form. -/
theorem lzc_abel (χ : DirichletCharacter ℂ N) (s : ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range M, χ ((n + 1 : ℕ) : ZMod N) * lzcF (n + 1) s =
      lzcQ χ M * lzcF (M + 1) s + ∑ n ∈ Finset.range M, lzcQ χ (n + 1) * (lzcF (n + 1) s - lzcF (n + 2) s) := by
  induction M with
  | zero => simp [lzcQ]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, lzcQ_succ]
    ring

/-- The Abel terms. -/
noncomputable def lzcT (χ : DirichletCharacter ℂ N) (n : ℕ) (s : ℂ) : ℂ :=
  lzcQ χ (n + 1) * (lzcF (n + 1) s - lzcF (n + 2) s)

/-- `G(s) = Σ_n Q(n+1)((n+1)^{-s} − (n+2)^{-s})`. -/
noncomputable def lzcG (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := ∑' n : ℕ, lzcT χ n s

theorem lzcT_norm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖lzcT χ n s‖ ≤ N * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := zg_cpow_sub_le (((n + 1 : ℕ) : ℝ)) ha s hs0 (by linarith) (((n + 1 : ℕ) : ℝ) + 1)
    ⟨by linarith, le_rfl⟩
  have hc : (((n + 2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  unfold lzcT lzcF
  rw [norm_mul, hc, norm_sub_rev]
  have h3 : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le
    · have : (1 : ℕ) ≤ n + 1 := by omega
      exact_mod_cast this
    · linarith
  calc ‖lzcQ χ (n + 1)‖ * ‖((((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)‖
      ≤ N * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) * ((((n + 1 : ℕ) : ℝ) + 1) - ((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul (lzcQ_norm_le χ hχ _) h (norm_nonneg _) (by positivity)
    _ = N * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring
    _ ≤ N * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by gcongr

theorem lzcT_differentiable (χ : DirichletCharacter ℂ N) (n : ℕ) : Differentiable ℂ (lzcT χ n) := by
  intro z
  have h1 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact_mod_cast this.ne'
  have h2 : (((n + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    exact_mod_cast this.ne'
  unfold lzcT lzcF
  exact ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))).const_mul _

theorem lzcG_differentiableAt (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (lzcG χ) s := by
  set U : Set ℂ := {z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | ‖z‖ < ‖s‖ + 1} with hUdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨hs, by show ‖s‖ < ‖s‖ + 1; linarith⟩
  have hd : DifferentiableOn ℂ (lzcG χ) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n : ℕ => lzcT χ n)
      (u := fun n : ℕ => N * (‖s‖ + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))
      (summable_shift_rpow.mul_left _)
      (fun n z _ => (lzcT_differentiable χ n z).differentiableWithinAt) hU ?_
    intro n z hz
    refine (lzcT_norm_le χ hχ n (le_of_lt hz.1)).trans ?_
    have hz3 : ‖z‖ ≤ ‖s‖ + 1 := le_of_lt hz.2
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have hN0 : (0 : ℝ) ≤ N := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz3 hN0) this
  exact hd.differentiableAt (hU.mem_nhds hsU)

theorem lzcT_summable (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    Summable (fun n => lzcT χ n s) :=
  Summable.of_norm_bounded (summable_shift_rpow.mul_left (N * ‖s‖)) (fun n => lzcT_norm_le χ hχ n hs)

/-- On `Re s > 1`, `L(s, χ) = G(s)`. -/
theorem lzc_L_eq_G_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = lzcG χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsum : LSeriesSummable (fun n => χ n) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hH : HasSum (fun n : ℕ => LSeries.term (fun n => χ n) s (n + 1)) (LSeries (fun n => χ n) s) := by
    have := hsum.hasSum
    rw [← hasSum_nat_add_iff' 1] at this
    simpa [LSeries.term_zero, LSeries] using this
  have hterm : ∀ n : ℕ, LSeries.term (fun n => χ n) s (n + 1) = χ ((n + 1 : ℕ) : ZMod N) * lzcF (n + 1) s := by
    intro n
    rw [LSeries.term_of_ne_zero (by omega)]
    unfold lzcF
    rw [Complex.cpow_neg]
    push_cast
    ring
  have hlim1 := hH.tendsto_sum_nat
  simp only [hterm] at hlim1
  -- the boundary term tends to `0`
  have hb : Tendsto (fun M : ℕ => lzcQ χ M * lzcF (M + 1) s) atTop (𝓝 0) := by
    have hbd : ∀ M : ℕ, ‖lzcQ χ M * lzcF (M + 1) s‖ ≤ N * ((M + 1 : ℕ) : ℝ) ^ (-s.re) := by
      intro M
      unfold lzcF
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
      exact mul_le_mul_of_nonneg_right (lzcQ_norm_le χ hχ M) (Real.rpow_nonneg (by positivity) _)
    have ht : Tendsto (fun M : ℕ => (N : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) atTop atTop := by
        have := tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
        refine this.congr (fun M => ?_)
        push_cast; ring
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp h1).const_mul (N : ℝ)
      simpa using this
    exact squeeze_zero_norm hbd ht
  have hlim2 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, lzcT χ n s) atTop (𝓝 (lzcG χ s)) :=
    (lzcT_summable χ hχ (by linarith)).hasSum.tendsto_sum_nat
  have hlim3 := hb.add hlim2
  rw [zero_add] at hlim3
  have heq : (fun M : ℕ => ∑ n ∈ Finset.range M, χ ((n + 1 : ℕ) : ZMod N) * lzcF (n + 1) s) =
      fun M => lzcQ χ M * lzcF (M + 1) s + ∑ n ∈ Finset.range M, lzcT χ n s := by
    funext M; rw [lzc_abel]; rfl
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim3

/-- **The continuation**: `L(s, χ) = G(s)` on `Re s > 1/2`, `χ ≠ 1`. -/
theorem lzc_L_eq_G (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s = lzcG χ s := by
  set U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    DifferentiableOn.analyticOnNhd (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hUo
  have hG : AnalyticOnNhd ℂ (lzcG χ) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (lzcG_differentiableAt χ hχ hz).differentiableWithinAt) hUo
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ U := by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] lzcG χ := by
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {w : ℂ | 1 < w.re} by show (1 : ℝ) < (2 : ℂ).re; norm_num)]
      with w hw
    exact lzc_L_eq_G_one χ hχ hw
  exact hL.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt (1 / 2)).isPreconnected h2 hev hs

/-- **Growth**: `‖L(s, χ)‖ ≤ N K ‖s‖` on `Re s > 1/2`. -/
theorem lzc_L_norm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ N * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) * ‖s‖ := by
  rw [lzc_L_eq_G χ hχ hs]
  unfold lzcG
  have hb := fun n => lzcT_norm_le χ hχ n (le_of_lt hs)
  calc ‖∑' n : ℕ, lzcT χ n s‖ ≤ ∑' n : ℕ, (N : ℝ) * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) :=
        tsum_of_norm_bounded (summable_shift_rpow.mul_left _).hasSum hb
    _ = N * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) * ‖s‖ := by rw [tsum_mul_left]; ring

end LFun

section Chi

variable {N : ℕ} [NeZero N]

/-- `Re F_χ(s) = Re(−L'/L)(s, χ)` for `Re s > 1`. -/
theorem reLDchi_eq_neg_logDeriv (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ReLDchi χ s = -((deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s).re) := by
  unfold ReLDchi
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs, DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← Complex.neg_re, ← neg_div]
  congr 1

/-- `Re F_χ(σ + it) ≤ F(σ)`. -/
theorem reLDchi_le_reLD (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ReLDchi χ s ≤ ReLD (s.re : ℂ) := by
  have hA := summable_twist_re χ hs
  have hB := summable_vonMangoldt_re (s := (s.re : ℂ)) (by rw [Complex.ofReal_re]; exact hs)
  refine hasSum_le (fun n => ?_) hA hB
  have h1 := Complex.re_le_norm
    (LSeries.term (fun m : ℕ => χ m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) s n)
  have h2 : ‖LSeries.term (fun m : ℕ => χ m * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) s n‖ ≤
      ‖LSeries.term vmC s n‖ := by
    refine LSeries.norm_term_le s ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
  have h3 : ‖LSeries.term vmC s n‖ = ‖LSeries.term vmC (s.re : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq, Complex.ofReal_re]
  obtain ⟨him, hre⟩ := term_vonMangoldt_real s.re n
  have h4 : ‖LSeries.term vmC (s.re : ℂ) n‖ = (LSeries.term vmC (s.re : ℂ) n).re := by
    rw [← Complex.re_add_im (LSeries.term vmC (s.re : ℂ) n), him]
    simp [abs_of_nonneg hre]
  linarith

theorem chi_lower (χ : DirichletCharacter ℂ N) (t : ℝ) :
    1 ≤ lzZ * ‖DirichletCharacter.LFunction χ (lzc0 t)‖ := by
  have hs : 1 < (lzc0 t).re := by simp [lzc0]; norm_num
  have h1 := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at h1
  refine one_le_of_mul_eq_one h1 (norm_LSeries_le_lzZ (fun n => ?_) (by simp [lzc0]))
  simp only [Pi.mul_apply, norm_mul]
  have hm : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    rw [Complex.norm_intCast]; exact_mod_cast this
  exact mul_le_one₀ (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) hm

/-- Growth of `L(s, χ)` on the disc: `χ ≠ 1` through Abel summation; `χ = 1` through `ζ` and the Euler factors. -/
theorem chi_grow (χ : DirichletCharacter ℂ N) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ t : ℝ, 2 ≤ |t| → ∀ z ∈ closedBall (lzc0 t) (2 / 5),
      ‖DirichletCharacter.LFunction χ z‖ ≤ G * |t| := by
  by_cases hχ : χ = 1
  · subst hχ
    refine ⟨(1 + 2 * lzK) * 2 ^ N.primeFactors.card, ?_, fun t ht z hz => ?_⟩
    · have := lzK_nonneg
      have h2 : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ (by norm_num)
      nlinarith
    obtain ⟨hzre, hz1, hzn, hz1n⟩ := lz_disc_geom ht hz
    have hdvd : 1 ∣ N := one_dvd N
    have hcl := DirichletCharacter.LFunction_changeLevel hdvd (1 : DirichletCharacter ℂ 1) (Or.inr hz1)
    rw [DirichletCharacter.changeLevel_one, DirichletCharacter.LFunction_modOne_eq] at hcl
    rw [hcl, norm_mul]
    have hP : ‖∏ p ∈ N.primeFactors, (1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-z))‖ ≤
        2 ^ N.primeFactors.card := by
      rw [norm_prod, ← Finset.prod_const (s := N.primeFactors) (2 : ℝ)]
      gcongr with p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      have hpz : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.prime_of_mem_primeFactors hp).pos, Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
      calc ‖1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-z)‖
          ≤ ‖(1 : ℂ)‖ + ‖(1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-z)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 * 1 := by
          rw [norm_one, norm_mul]
          gcongr
          exact DirichletCharacter.norm_le_one _ _
        _ = 2 := by norm_num
    have hζ := zeta_grow ht hz
    calc ‖riemannZeta z‖ * ‖∏ p ∈ N.primeFactors, (1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-z))‖
        ≤ ((1 + 2 * lzK) * |t|) * 2 ^ N.primeFactors.card :=
          mul_le_mul hζ hP (norm_nonneg _) (by have := lzK_nonneg; positivity)
      _ = (1 + 2 * lzK) * 2 ^ N.primeFactors.card * |t| := by ring
  · refine ⟨max 1 (2 * N * lzK), le_max_left _ _, fun t ht z hz => ?_⟩
    obtain ⟨hzre, hz1, hzn, hz1n⟩ := lz_disc_geom ht hz
    have h := lzc_L_norm_le χ hχ hzre
    have hK := lzK_nonneg
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc ‖DirichletCharacter.LFunction χ z‖ ≤ N * lzK * ‖z‖ := h
      _ ≤ N * lzK * (2 * |t|) := mul_le_mul_of_nonneg_left hzn (by positivity)
      _ = (2 * N * lzK) * |t| := by ring
      _ ≤ max 1 (2 * N * lzK) * |t| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg t)

theorem chi_bounds (χ : DirichletCharacter ℂ N) :
    (∃ B : ℝ, ShiftBoundChi χ B) ∧ (∃ D : ℝ, ZeroBoundChi χ D) := by
  obtain ⟨G, hG1, hG⟩ := chi_grow χ
  have hb := generic_bounds (DirichletCharacter.LFunction χ) (ReLDchi χ) (G := G)
    (A1 := ReLD ((11 / 10 : ℝ) : ℂ)) hG1
    (fun z hz => DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)) hG (chi_lower χ)
    (fun s hs => reLDchi_eq_neg_logDeriv χ hs)
    (fun σ t hσ => by
      have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      have h1 := reLDchi_le_reLD χ (s := (σ : ℂ) + (t : ℂ) * I) (by rw [hre]; linarith)
      rw [hre] at h1
      exact h1.trans (reLD_antitone (by norm_num) hσ))
    (fun s hs => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (by
        intro h; rw [h, Complex.one_re] at hs; linarith)) hs.le)
    (fun u hu hu1 => by
      by_contra h'; push Not at h'
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hu1) h' hu)
  exact ⟨by obtain ⟨B, hB⟩ := hb.1; exact ⟨B, hB⟩, by obtain ⟨D, hD⟩ := hb.2; exact ⟨D, hD⟩⟩

/-- **The shift bound for every `L(s, χ)`, proved** (the trivial character included). -/
theorem shiftBoundChi_exists (χ : DirichletCharacter ℂ N) : ∃ B : ℝ, ShiftBoundChi χ B := (chi_bounds χ).1

/-- **Landau's bound at a zero of `L(s, χ)`, proved.** -/
theorem zeroBoundChi_exists (χ : DirichletCharacter ℂ N) : ∃ D : ℝ, ZeroBoundChi χ D := (chi_bounds χ).2

/-- **The de la Vallée Poussin region for every `L(s, χ)`, `χ ≠ 1`, proved.** -/
theorem zeroFreeRegionChi_exists (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ZeroFreeRegionChi χ c := by
  obtain ⟨B, hB⟩ := shiftBoundChi_exists (χ ^ 2)
  obtain ⟨D, hD⟩ := zeroBoundChi_exists χ
  exact zeroFreeRegionChi_of_two_bounds χ hχ hB hD

end Chi

end AST.LEFM.RH
