import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# AST.LEFM — the terms of the continuation of `ζ` to `Re s > 1/2` (version 27, part 1)

For `n ≥ 1` let `g_n(s) = n^{−s} − ∫_n^{n+1} x^{−s} dx`, written in closed form
`g_n(s) = n^{−s} − ((n+1)^{1−s} − n^{1−s})/(1−s)` (`zgTerm`). This file proves

* `zgTerm_norm_le`: `‖g_n(s)‖ ≤ ‖s‖ n^{−Re s−1}`, by the mean value inequality applied twice (no integrals);
* `zgTerm_norm_le_half`: for `Re s ≥ 1/2`, `‖g_{n+1}(s)‖ ≤ ‖s‖ (n+1)^{−3/2}`, a summable bound;
* `zgSeries_differentiableAt`: `s ↦ Σ_n g_{n+1}(s)` is complex differentiable on `Re s > 1/2`, `s ≠ 1`.

`ZetaGrowthCont.lean` identifies `1/(s−1) + Σ g_{n+1}(s)` with `ζ(s)` and deduces the growth bound.
-/

namespace AST.LEFM.RH

open Filter Topology

/-- `g_n(s) = n^{−s} − ((n+1)^{1−s} − n^{1−s})/(1−s)`, the `n`-th term of the continuation. -/
noncomputable def zgTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((n : ℝ) : ℂ) ^ (-s) - ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s + 1) - ((n : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1)

/-- Mean value bound: `‖x^{−s} − a^{−s}‖ ≤ ‖s‖ a^{−Re s−1} (x − a)` for `a ≤ x ≤ a + 1`. -/
theorem zg_cpow_sub_le (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : s ≠ 0) (hsr : -1 ≤ s.re) :
    ∀ x ∈ Set.Icc a (a + 1),
      ‖((x : ℝ) : ℂ) ^ (-s) - ((a : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) * (x - a) := by
  have hd : ∀ u ∈ Set.Icc a (a + 1), HasDerivWithinAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-s))
      ((-s) * ((u : ℝ) : ℂ) ^ (-s - 1)) (Set.Icc a (a + 1)) u := by
    intro u hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
    exact (hasDerivAt_ofReal_cpow_const hu0 (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico a (a + 1), ‖(-s) * ((u : ℝ) : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro u hu
    have hupos : 0 < u := lt_of_lt_of_le ha hu.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hupos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hu.1 (by linarith)) (norm_nonneg _)
  exact norm_image_sub_le_of_norm_deriv_le_segment' hd hb

/-- The term bound for a real base `a > 0`. -/
theorem zg_aux (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsr : -1 ≤ s.re) :
    ‖((a : ℝ) : ℂ) ^ (-s) - ((((a + 1 : ℝ)) : ℂ) ^ (-s + 1) - ((a : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1)‖
      ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hr : -s ≠ -1 := fun h => hs1 (neg_inj.mp h)
  have hd : ∀ u ∈ Set.Icc a (a + 1), HasDerivWithinAt
      (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-s + 1) / (-s + 1) - ((a : ℝ) : ℂ) ^ (-s + 1) / (-s + 1)
        - ((y - a : ℝ) : ℂ) * ((a : ℝ) : ℂ) ^ (-s))
      (((u : ℝ) : ℂ) ^ (-s) - ((a : ℝ) : ℂ) ^ (-s)) (Set.Icc a (a + 1)) u := by
    intro u hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
    have h1 := hasDerivAt_ofReal_cpow_const' hu0 hr
    have h3 : HasDerivAt (fun y : ℝ => ((y - a : ℝ) : ℂ) * ((a : ℝ) : ℂ) ^ (-s))
        (((1 : ℝ) : ℂ) * ((a : ℝ) : ℂ) ^ (-s)) u :=
      (((hasDerivAt_id u).sub_const a).ofReal_comp).mul_const _
    have h4 := (h1.sub_const (((a : ℝ) : ℂ) ^ (-s + 1) / (-s + 1))).sub h3
    refine h4.hasDerivWithinAt.congr_deriv ?_
    simp
  have hb : ∀ u ∈ Set.Ico a (a + 1), ‖((u : ℝ) : ℂ) ^ (-s) - ((a : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro u hu
    have h := zg_cpow_sub_le a ha s hs0 hsr u ⟨hu.1, hu.2.le⟩
    have hua : u - a ≤ 1 := by linarith [hu.2]
    have hC : 0 ≤ ‖s‖ * a ^ (-s.re - 1) := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ha.le _)
    calc ‖((u : ℝ) : ℂ) ^ (-s) - ((a : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) * (u - a) := h
      _ ≤ ‖s‖ * a ^ (-s.re - 1) * 1 := mul_le_mul_of_nonneg_left hua hC
      _ = ‖s‖ * a ^ (-s.re - 1) := mul_one _
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (a + 1) ⟨by linarith, le_rfl⟩
  have e : ((a : ℝ) : ℂ) ^ (-s) - ((((a + 1 : ℝ)) : ℂ) ^ (-s + 1) - ((a : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1)
      = -((((a + 1 : ℝ) : ℂ) ^ (-s + 1) / (-s + 1) - ((a : ℝ) : ℂ) ^ (-s + 1) / (-s + 1)
            - (((a + 1) - a : ℝ) : ℂ) * ((a : ℝ) : ℂ) ^ (-s))
          - (((a : ℝ) : ℂ) ^ (-s + 1) / (-s + 1) - ((a : ℝ) : ℂ) ^ (-s + 1) / (-s + 1)
            - ((a - a : ℝ) : ℂ) * ((a : ℝ) : ℂ) ^ (-s))) := by
    push_cast
    ring
  rw [e, norm_neg]
  have hfin : ‖s‖ * a ^ (-s.re - 1) * ((a + 1) - a) = ‖s‖ * a ^ (-s.re - 1) := by ring
  rw [← hfin]
  first
    | exact hmvt
    | simpa using hmvt

/-- **The term bound**: `‖g_n(s)‖ ≤ ‖s‖ n^{−Re s−1}` for `n ≥ 1`. -/
theorem zgTerm_norm_le (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsr : -1 ≤ s.re) :
    ‖zgTerm n s‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have ha : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold zgTerm
  exact zg_aux (n : ℝ) ha s hs0 hs1 hsr

/-- `Σ_n (n+1)^{−3/2}` converges. -/
theorem summable_shift_rpow : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 2)) := Real.summable_nat_rpow.mpr (by norm_num)
  first
    | exact h.comp_injective (add_left_injective 1)
    | exact (summable_nat_add_iff 1).mpr h

/-- For `Re s ≥ 1/2`: `‖g_{n+1}(s)‖ ≤ ‖s‖ (n+1)^{−3/2}`. -/
theorem zgTerm_norm_le_half (n : ℕ) (s : ℂ) (hs1 : s ≠ 1) (hsr : 1 / 2 ≤ s.re) :
    ‖zgTerm (n + 1) s‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hsr
  refine (zgTerm_norm_le (n + 1) (by omega) s hs0 hs1 (by linarith)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le
  · have h1 : (1 : ℕ) ≤ n + 1 := by omega
    exact_mod_cast h1
  · linarith

/-- Each term is complex differentiable away from `s = 1`. -/
theorem zgTerm_differentiableAt (n : ℕ) {s : ℂ} (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (fun z : ℂ => zgTerm (n + 1) z) s := by
  have hr1 : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  have hc1 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact_mod_cast this.ne'
  have hc2 : ((((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  have hlin : DifferentiableAt ℂ (fun z : ℂ => -z + 1) s :=
    (differentiableAt_id.neg).add_const 1
  have hneg : DifferentiableAt ℂ (fun z : ℂ => -z) s := differentiableAt_id.neg
  show DifferentiableAt ℂ (fun z : ℂ => (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-z)
      - (((((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) ^ (-z + 1) - (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-z + 1)) / (-z + 1)) s
  exact (hneg.const_cpow (Or.inl hc1)).sub
    (((hlin.const_cpow (Or.inl hc2)).sub (hlin.const_cpow (Or.inl hc1))).div hlin hr1)

/-- `s ↦ Σ_n g_{n+1}(s)` is complex differentiable at every `s` with `Re s > 1/2`, `s ≠ 1`. -/
theorem zgSeries_differentiableAt {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (fun z : ℂ => ∑' n : ℕ, zgTerm (n + 1) z) s := by
  have hU : IsOpen ({z : ℂ | 1 / 2 < z.re} ∩ ({z : ℂ | z ≠ 1} ∩ {z : ℂ | ‖z‖ < ‖s‖ + 1})) := by
    refine (isOpen_lt continuous_const Complex.continuous_re).inter (IsOpen.inter ?_ ?_)
    · first
        | exact isOpen_ne
        | exact isOpen_compl_singleton
    · exact isOpen_lt continuous_norm continuous_const
  have hR : ‖s‖ < ‖s‖ + 1 := by linarith
  have hsU : s ∈ ({z : ℂ | 1 / 2 < z.re} ∩ ({z : ℂ | z ≠ 1} ∩ {z : ℂ | ‖z‖ < ‖s‖ + 1})) :=
    Set.mem_inter hs (Set.mem_inter hs1 hR)
  have hd : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, zgTerm (n + 1) z)
      ({z : ℂ | 1 / 2 < z.re} ∩ ({z : ℂ | z ≠ 1} ∩ {z : ℂ | ‖z‖ < ‖s‖ + 1})) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n : ℕ => fun z : ℂ => zgTerm (n + 1) z)
      (u := fun n : ℕ => (‖s‖ + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))
      (summable_shift_rpow.mul_left (‖s‖ + 1))
      (fun n z hz => (zgTerm_differentiableAt n (show z ≠ 1 from hz.2.1)).differentiableWithinAt) hU ?_
    intro n z hz
    have hz1 : 1 / 2 < z.re := hz.1
    have hz2 : z ≠ 1 := hz.2.1
    have hz3 : ‖z‖ < ‖s‖ + 1 := hz.2.2
    have h1 := zgTerm_norm_le_half n z hz2 (le_of_lt hz1)
    have h2 : ‖z‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤ (‖s‖ + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (le_of_lt hz3) (Real.rpow_nonneg (by positivity) _)
    exact h1.trans h2
  exact hd.differentiableAt (hU.mem_nhds hsU)

end AST.LEFM.RH
