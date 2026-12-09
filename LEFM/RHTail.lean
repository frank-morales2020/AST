import AST.LEFM

/-!
# AST.LEFM — Riemann Hypothesis layer

The six-prime kernel `E_LEFM` has no zeros for `0 < Re s`
(`E_LEFM_ne_zero_of_re_pos`), so every nontrivial zero of ζ lives in the tail
`zetaTail s = ζ(s) / E_LEFM(s)`. This file makes that precise and restates RH
as a property of the tail. Everything here is unconditional.
-/

namespace AST.LEFM.RH

/-- The part of ζ not carried by the anchor kernel `R`. -/
noncomputable def zetaTail (s : ℂ) : ℂ := riemannZeta s / E_LEFM s

/-- Factorization of ζ through the kernel, valid on the whole half-plane `0 < Re s`. -/
theorem zeta_eq_E_mul_tail {s : ℂ} (hs : 0 < s.re) :
    riemannZeta s = E_LEFM s * zetaTail s := by
  have hE : E_LEFM s ≠ 0 := E_LEFM_ne_zero_of_re_pos hs
  unfold zetaTail
  first
    | (field_simp [hE]; done)
    | (field_simp [hE]; ring)
    | (simp [hE]; done)
    | (rw [mul_comm, div_mul_cancel₀ _ hE])
    | (rw [mul_div_cancel₀ _ hE])
    | (rw [mul_comm, div_mul_cancel _ hE])

/-- Zero transfer: for `0 < Re s`, ζ vanishes exactly where its tail does. -/
theorem zeta_eq_zero_iff_tail_eq_zero {s : ℂ} (hs : 0 < s.re) :
    riemannZeta s = 0 ↔ zetaTail s = 0 := by
  have hE : E_LEFM s ≠ 0 := E_LEFM_ne_zero_of_re_pos hs
  unfold zetaTail
  constructor
  · intro h
    rw [h, zero_div]
  · intro h
    rcases div_eq_zero_iff.mp h with h1 | h1
    · exact h1
    · exact absurd h1 hE

/-- Unconditional: the kernel never vanishes at a nontrivial zero of ζ. -/
theorem E_LEFM_ne_zero_at_nontrivial_zero {s : ℂ} (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) : E_LEFM s ≠ 0 :=
  E_LEFM_ne_zero_of_re_pos (nontrivial_zero_re_pos hZero hNotTriv)

/-- Unconditional: no local factor of the kernel vanishes at a nontrivial zero. -/
theorem local_factors_ne_zero_at_nontrivial_zero {s : ℂ} (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) :
    ∀ p ∈ R, 1 - (p : ℂ) ^ (-s) ≠ 0 :=
  (E_LEFM_ne_zero_iff_factors_ne_zero s).mp
    (E_LEFM_ne_zero_at_nontrivial_zero hZero hNotTriv)

/-- Every nontrivial zero of ζ is a zero of the tail. -/
theorem tail_eq_zero_of_nontrivial_zero {s : ℂ} (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) : zetaTail s = 0 :=
  (zeta_eq_zero_iff_tail_eq_zero (nontrivial_zero_re_pos hZero hNotTriv)).mp hZero

/-- RH stated for the tail alone. -/
def TailHypothesis : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → zetaTail s = 0 → s.re = 1 / 2

/-- RH is exactly a statement about the tail `ζ / E_LEFM`. -/
theorem riemannHypothesis_iff_tailHypothesis : RiemannHypothesis ↔ TailHypothesis := by
  constructor
  · intro hRH s hpos hlt hTail
    have hZero : riemannZeta s = 0 := (zeta_eq_zero_iff_tail_eq_zero hpos).mpr hTail
    have hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have hre : s.re = -2 * ((n : ℝ) + 1) := by
        rw [hn]
        simp [Complex.mul_re] <;> ring
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hOne : s ≠ 1 := by
      intro h1
      first
        | (rw [h1, Complex.one_re] at hlt; exact lt_irrefl _ hlt)
        | (subst h1; simp at hlt)
    exact hRH s hZero hNotTriv hOne
  · intro hT s hZero hNotTriv _hOne
    obtain ⟨hpos, hlt⟩ := nontrivial_zero_mem_critical_strip hZero hNotTriv
    exact hT s hpos hlt ((zeta_eq_zero_iff_tail_eq_zero hpos).mp hZero)

/-- On the critical line ζ is at most the Lean kernel bound times its tail. -/
theorem norm_zeta_le_on_critical_line {s : ℂ} (hs : s.re = 1 / 2) :
    ‖riemannZeta s‖ ≤ (1 - eulerAttenuation)⁻¹ * ‖zetaTail s‖ := by
  have hpos : 0 < s.re := by rw [hs]; norm_num
  rw [zeta_eq_E_mul_tail hpos, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_E_LEFM_le_inv_one_sub_eulerAttenuation ((unitaryBalanceOnR_iff_re_eq_half s).mpr hs))
    (norm_nonneg _)

/-- A point with positive real part is never a trivial zero. -/
theorem not_trivial_of_re_pos {s : ℂ} (hs : 0 < s.re) : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
  rintro ⟨n, hn⟩
  have hre : s.re = -2 * ((n : ℝ) + 1) := by
    rw [hn]
    simp [Complex.mul_re] <;> ring
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Tail zeros in the critical strip are symmetric under `s ↦ 1 - s`. -/
theorem tail_zero_one_sub {s : ℂ} (hpos : 0 < s.re) (hlt : s.re < 1)
    (hTail : zetaTail s = 0) : zetaTail (1 - s) = 0 := by
  have hZero : riemannZeta s = 0 := (zeta_eq_zero_iff_tail_eq_zero hpos).mpr hTail
  have hZ1 : riemannZeta (1 - s) = 0 := zeta_zero_one_sub hZero (not_trivial_of_re_pos hpos)
  have hre : (1 - s).re = 1 - s.re := by
    first
      | simp
      | rw [Complex.sub_re, Complex.one_re]
  have hpos1 : 0 < (1 - s).re := by rw [hre]; linarith
  exact (zeta_eq_zero_iff_tail_eq_zero hpos1).mp hZ1

/-- RH for the tail is equivalent to: no tail zero with `1/2 < Re s < 1`. -/
theorem tailHypothesis_iff_no_tail_zero_re_gt_half :
    TailHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → zetaTail s ≠ 0 := by
  constructor
  · intro hT s hgt hlt hTail
    have hpos : 0 < s.re := by linarith
    have hEq := hT s hpos hlt hTail
    linarith
  · intro hNo s hpos hlt hTail
    have hre : (1 - s).re = 1 - s.re := by
      first
        | simp
        | rw [Complex.sub_re, Complex.one_re]
    rcases lt_trichotomy s.re (1 / 2) with h | h | h
    · exact absurd (tail_zero_one_sub hpos hlt hTail)
        (hNo (1 - s) (by rw [hre]; linarith) (by rw [hre]; linarith))
    · exact h
    · exact absurd hTail (hNo s h hlt)

/-- One local factor on the balance line is bounded below by `(1 + p^(-1/2))⁻¹`. -/
lemma inv_one_add_le_factor_inv {p : ℕ} (hp : Nat.Prime p) {s : ℂ}
    (hBal : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-(1 / 2 : ℝ))) :
    (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ ‖1 - (p : ℂ) ^ (-s)‖⁻¹ := by
  have hNe : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
    intro hZero
    have hEq : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hZero).symm
    have hNorm : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [hEq, norm_one]
    rw [hBal] at hNorm
    exact ne_of_lt (prime_rpow_neg_half_bounds_of_prime hp).2 hNorm
  have hPos : 0 < ‖1 - (p : ℂ) ^ (-s)‖ := by
    first
      | exact norm_pos_iff.mpr hNe
      | exact norm_pos_iff'.mpr hNe
      | exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_ne_zero_iff.mpr hNe))
  refine inv_anti₀ hPos ?_
  calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ = 1 + (p : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [norm_one, hBal]

/-- Product form of the lower bound over any finite prime set on the balance line. -/
lemma prod_inv_one_add_le {T : Finset ℕ} (hPrime : ∀ p ∈ T, Nat.Prime p) {s : ℂ}
    (hBal : UnitaryBalanceOn T s) :
    (∏ p ∈ T, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ≤ ∏ p ∈ T, ‖1 - (p : ℂ) ^ (-s)‖⁻¹ := by
  induction T using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hPrimeT : ∀ p ∈ t, Nat.Prime p := fun p hp => hPrime p (Finset.mem_insert_of_mem hp)
    have hBalT : UnitaryBalanceOn t s := fun p hp => hBal p (Finset.mem_insert_of_mem hp)
    have ihT :
        (∏ p ∈ t, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ≤ ∏ p ∈ t, ‖1 - (p : ℂ) ^ (-s)‖⁻¹ :=
      ih hPrimeT hBalT
    have bA :
        (1 + (a : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ ‖1 - (a : ℂ) ^ (-s)‖⁻¹ :=
      inv_one_add_le_factor_inv (hPrime a (Finset.mem_insert_self a t))
        (hBal a (Finset.mem_insert_self a t))
    have rA : 0 ≤ ‖1 - (a : ℂ) ^ (-s)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have hTailNonneg : 0 ≤ ∏ p ∈ t, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
      Finset.prod_nonneg (fun p hp => inv_nonneg.mpr (by
        have h0 := (prime_rpow_neg_half_bounds_of_prime (hPrimeT p hp)).1
        linarith))
    have step1 :
        (1 + (a : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (∏ p ∈ t, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ≤
          ‖1 - (a : ℂ) ^ (-s)‖⁻¹ * (∏ p ∈ t, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) :=
      mul_le_mul_of_nonneg_right bA hTailNonneg
    have step2 :
        ‖1 - (a : ℂ) ^ (-s)‖⁻¹ * (∏ p ∈ t, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ≤
          ‖1 - (a : ℂ) ^ (-s)‖⁻¹ * ∏ p ∈ t, ‖1 - (p : ℂ) ^ (-s)‖⁻¹ :=
      mul_le_mul_of_nonneg_left ihT rA
    exact le_trans step1 step2

/-- On the critical line the kernel is bounded BELOW: `|E_LEFM| ≥ ∏ (1 + p^(-1/2))⁻¹`. -/
theorem norm_E_LEFM_ge_on_critical_line {s : ℂ} (hs : s.re = 1 / 2) :
    ∏ p ∈ R, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ ‖E_LEFM s‖ := by
  have hBal : UnitaryBalanceOn R s :=
    (unitaryBalanceOn_R_iff s).mpr ((unitaryBalanceOnR_iff_re_eq_half s).mpr hs)
  rw [norm_E_LEFM]
  exact prod_inv_one_add_le (fun p hp => mem_R_prime hp) hBal

end AST.LEFM.RH
