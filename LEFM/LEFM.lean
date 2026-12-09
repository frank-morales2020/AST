import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# AST.LEFM

Universal Laplace-Euler-Fourier-Mellin (LEFM) kernel formalization spanning:
1. The finite prime anchor kernel R = {2, 3, 5, 7, 11, 13}.
2. Arbitrary finite prime sets `S : Finset ℕ`, cutoffs `N` (`primesUpTo N`),
   and post-13 prime tails (`primesAfter13UpTo N`), including exact decomposition
   `primesUpTo N = R ∪ primesAfter13UpTo N` for `13 ≤ N`.
3. Selective Approve After 13 Bootstrap (`SelectivePost13Bootstrap N A`),
   forming `selectiveKernel A = R ∪ A` for any selectively approved post-13
   prime subset `A ⊆ primesAfter13UpTo N`.
4. Universal unitary-balance characterizations, attenuation bounds, and
   product norm bounds across prime sets and all primes.
5. Euler-product bridge: `E_LEFM_on (primesUpTo N) s → ζ(s)` for `1 < Re s`,
   with the post-13 tail converging to `ζ(s) / E_LEFM(s)`.
6. Laplace / Fourier / Mellin layers: `p^{-s} = e^{-s log p}` (Laplace kernel),
   its split into real damping × unit Fourier phase, and `p^{-s}` as the Mellin
   multiplier of dilation by `p` (each Euler factor is a Mellin symbol).
7. AST operator `ASTGain α S s = (1 - α) + α · E_LEFM_on S s` with norm bounds
   (including `α = 1/4`) and convergence to `(1 - α) + α ζ(s)`.
8. Critical-strip layer (unconditional): every nontrivial zero of ζ satisfies
   `0 < Re s < 1`, the reflection `s ↦ 1 - s` maps nontrivial zeros to nontrivial
   zeros, and `SpectralTrapBridge ↔ RiemannHypothesis`. Nothing in this layer
   assumes RH.
9. Green-Tao layer (unconditional): the Hardy-Littlewood singular series for
   `k`-term APs of primes factors through `E_LEFM_on` evaluated at `s = 1`.

Note: `SpectralTrapBridge` below is equivalent to the Riemann Hypothesis
(by `unitaryBalanceOnR_iff_re_eq_half`), so the final theorem is a restatement,
not a reduction.

Note: the RH-conditional theorems in this file (`zeta_zero_re_eq_half` and the
six that follow) are properties of the LEFM kernel. They are distinct from the
classical RH consequences tabulated elsewhere in this project, which are checked
numerically and are not formalized here.
-/

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace AST.LEFM

open Complex Finset

def R : Finset ℕ := {2, 3, 5, 7, 11, 13}

def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter Nat.Prime

def primesAfter13UpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 14 N).filter Nat.Prime

/-- Selective Approve After 13 Bootstrap: `A` is a selectively approved subset
    of post-13 primes up to cutoff `N`. -/
def SelectivePost13Bootstrap (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ primesAfter13UpTo N

/-- Bootstrapped kernel combining the 6-prime anchor `R` with selectively
    approved post-13 primes `A`. -/
def selectiveKernel (A : Finset ℕ) : Finset ℕ :=
  R ∪ A

lemma mem_primesUpTo_prime {N p : ℕ} (hp : p ∈ primesUpTo N) : Nat.Prime p :=
  (Finset.mem_filter.mp hp).2

lemma mem_primesAfter13UpTo_prime {N p : ℕ} (hp : p ∈ primesAfter13UpTo N) : Nat.Prime p :=
  (Finset.mem_filter.mp hp).2

lemma mem_primesAfter13UpTo_gt_13 {N p : ℕ} (hp : p ∈ primesAfter13UpTo N) : 13 < p := by
  have hIcc : p ∈ Finset.Icc 14 N := (Finset.mem_filter.mp hp).1
  have h14 : 14 ≤ p := (Finset.mem_Icc.mp hIcc).1
  omega

lemma disjoint_R_primesAfter13UpTo (N : ℕ) : Disjoint R (primesAfter13UpTo N) := by
  rw [Finset.disjoint_left]
  intro p hpR hpTail
  have hGt13 : 13 < p := mem_primesAfter13UpTo_gt_13 hpTail
  fin_cases hpR <;> omega

lemma R_subset_primesUpTo_13 : R ⊆ primesUpTo 13 := by
  intro p hp
  fin_cases hp <;> decide

lemma primesUpTo_eq_R_union_after13 {N : ℕ} (hN : 13 ≤ N) :
    primesUpTo N = R ∪ primesAfter13UpTo N := by
  ext p
  simp only [primesUpTo, primesAfter13UpTo, R, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h2, hpN⟩, hpPrime⟩
    by_cases hp13 : p ≤ 13
    · left
      have hpLt14 : p < 14 := by omega
      interval_cases p <;> simp at hpLt14 ⊢ <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) |
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) |
        (revert hpPrime; decide)
    · right
      exact ⟨⟨by omega, hpN⟩, hpPrime⟩
  · rintro (hR | ⟨⟨h14, hpN⟩, hpPrime⟩)
    · rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨by decide, by omega⟩, by decide⟩
    · exact ⟨⟨by omega, hpN⟩, hpPrime⟩

theorem mem_R_prime {p : ℕ} (hp : p ∈ R) : Nat.Prime p := by
  fin_cases hp <;> decide

theorem one_lt_mem_R {p : ℕ} (hp : p ∈ R) : 1 < p :=
  (mem_R_prime hp).one_lt

theorem mem_R_pos {p : ℕ} (hp : p ∈ R) : 0 < p :=
  (mem_R_prime hp).pos

/-! ## Selective Post-13 Bootstrap Properties -/

lemma selective_approved_prime {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) {p : ℕ} (hp : p ∈ A) :
    Nat.Prime p :=
  mem_primesAfter13UpTo_prime (hSel hp)

lemma selective_approved_gt_13 {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) {p : ℕ} (hp : p ∈ A) :
    13 < p :=
  mem_primesAfter13UpTo_gt_13 (hSel hp)

lemma disjoint_R_selective {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) :
    Disjoint R A :=
  Finset.disjoint_of_subset_right hSel (disjoint_R_primesAfter13UpTo N)

lemma selectiveKernel_prime {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) (p : ℕ) (hp : p ∈ selectiveKernel A) :
    Nat.Prime p := by
  rcases Finset.mem_union.mp hp with hpR | hpA
  · exact mem_R_prime hpR
  · exact selective_approved_prime hSel hpA

lemma selectiveKernel_nonempty (A : Finset ℕ) : (selectiveKernel A).Nonempty :=
  ⟨2, Finset.mem_union_left _ (by decide)⟩

lemma R_subset_selectiveKernel (A : Finset ℕ) : R ⊆ selectiveKernel A :=
  Finset.subset_union_left

lemma selectiveKernel_subset_primesUpTo {N : ℕ} {A : Finset ℕ}
    (hN : 13 ≤ N) (hSel : SelectivePost13Bootstrap N A) :
    selectiveKernel A ⊆ primesUpTo N := by
  rw [primesUpTo_eq_R_union_after13 hN]
  exact Finset.union_subset_union_right hSel

noncomputable def E_LEFM (s : ℂ) : ℂ :=
  ∏ p ∈ R, (1 - (p : ℂ) ^ (-s))⁻¹

noncomputable def E_LEFM_on (S : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, (1 - (p : ℂ) ^ (-s))⁻¹

noncomputable def eulerAttenuation : ℝ :=
  1 - ∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))

noncomputable def eulerAttenuationOn (S : Finset ℕ) : ℝ :=
  1 - ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))

def UnitaryBalanceOnR (s : ℂ) : Prop :=
  ∀ p ∈ R, ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-(1 / 2 : ℝ))

def UnitaryBalanceOn (S : Finset ℕ) (s : ℂ) : Prop :=
  ∀ p ∈ S, ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-(1 / 2 : ℝ))

def FullPrimeUnitaryBalance (s : ℂ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-(1 / 2 : ℝ))

lemma E_LEFM_on_R_eq (s : ℂ) : E_LEFM_on R s = E_LEFM s := rfl

lemma eulerAttenuationOn_R_eq : eulerAttenuationOn R = eulerAttenuation := rfl

lemma unitaryBalanceOn_R_iff (s : ℂ) : UnitaryBalanceOn R s ↔ UnitaryBalanceOnR s := Iff.rfl

lemma norm_prime_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have h1 : ‖((p : ℝ) : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-s)
  simpa [Complex.ofReal_natCast, Complex.neg_re] using h1

theorem unitaryBalanceOnR_iff_re_eq_half (s : ℂ) :
    UnitaryBalanceOnR s ↔ s.re = 1 / 2 := by
  constructor
  · intro hBal
    have h2 : (2 : ℕ) ∈ R := by decide
    have hEq := hBal 2 h2
    rw [norm_prime_cpow_neg (by decide) s] at hEq
    norm_num at hEq
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.exp_eq_exp] at hEq
    have hLogNe : Real.log 2 ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hMul : Real.log 2 * (-s.re) = Real.log 2 * (-(1 / 2 : ℝ)) := by
      simpa [mul_comm] using hEq
    have hNeg : -s.re = -(1 / 2 : ℝ) := mul_left_cancel₀ hLogNe hMul
    linarith
  · intro hRe p hp
    rw [norm_prime_cpow_neg (mem_R_pos hp) s, hRe]

theorem unitaryBalanceOn_iff_re_eq_half {S : Finset ℕ} (hNonempty : S.Nonempty)
    (hPrime : ∀ p ∈ S, Nat.Prime p) (s : ℂ) :
    UnitaryBalanceOn S s ↔ s.re = 1 / 2 := by
  constructor
  · intro hBal
    obtain ⟨p₀, hp₀⟩ := hNonempty
    have hpPrime : Nat.Prime p₀ := hPrime p₀ hp₀
    have hpGt1R : (1 : ℝ) < (p₀ : ℝ) := Nat.one_lt_cast.mpr hpPrime.one_lt
    have hpPosR : (0 : ℝ) < (p₀ : ℝ) := lt_trans zero_lt_one hpGt1R
    have hEq := hBal p₀ hp₀
    rw [norm_prime_cpow_neg hpPrime.pos s] at hEq
    rw [Real.rpow_def_of_pos hpPosR, Real.rpow_def_of_pos hpPosR, Real.exp_eq_exp] at hEq
    have hLogNe : Real.log (p₀ : ℝ) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one hpPosR (ne_of_gt hpGt1R)
    have hMul : Real.log (p₀ : ℝ) * (-s.re) = Real.log (p₀ : ℝ) * (-(1 / 2 : ℝ)) := by
      simpa [mul_comm] using hEq
    have hNeg : -s.re = -(1 / 2 : ℝ) := mul_left_cancel₀ hLogNe hMul
    linarith
  · intro hRe p hp
    rw [norm_prime_cpow_neg (hPrime p hp).pos s, hRe]

theorem unitaryBalance_selective_iff_re_eq_half {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) (s : ℂ) :
    UnitaryBalanceOn (selectiveKernel A) s ↔ s.re = 1 / 2 :=
  unitaryBalanceOn_iff_re_eq_half (selectiveKernel_nonempty A) (selectiveKernel_prime hSel) s

theorem fullPrimeUnitaryBalance_iff_re_eq_half (s : ℂ) :
    FullPrimeUnitaryBalance s ↔ s.re = 1 / 2 := by
  constructor
  · intro hFull
    exact (unitaryBalanceOnR_iff_re_eq_half s).mp
      (fun p hp => hFull p (mem_R_prime hp))
  · intro hRe p hp
    rw [norm_prime_cpow_neg hp.pos s, hRe]

theorem universal_rpow_neg_balance_iff (σ : ℝ) :
    (∀ p : ℕ, Nat.Prime p → (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-(1 / 2 : ℝ))) ↔ σ = 1 / 2 := by
  constructor
  · intro hAll
    have h2 : (2 : ℝ) ^ (-σ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := hAll 2 (by decide)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.exp_eq_exp] at h2
    have hLogNe : Real.log 2 ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hMul : Real.log 2 * (-σ) = Real.log 2 * (-(1 / 2 : ℝ)) := by
      simpa [mul_comm] using h2
    have hNeg : -σ = -(1 / 2 : ℝ) := mul_left_cancel₀ hLogNe hMul
    linarith
  · intro hσ p _
    rw [hσ]

lemma prime_rpow_neg_half_bounds {p : ℕ} (hp : p ∈ R) :
    0 < (p : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (one_lt_mem_R hp)
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  refine ⟨Real.rpow_pos_of_pos hp_pos _, ?_⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by norm_num)

lemma prime_rpow_neg_half_bounds_of_prime {p : ℕ} (hp : Nat.Prime p) :
    0 < (p : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  refine ⟨Real.rpow_pos_of_pos hp_pos _, ?_⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by norm_num)

lemma euler_factor_bounds {p : ℕ} (hp : p ∈ R) :
    0 < 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) ∧ 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
  obtain ⟨hpos, hlt1⟩ := prime_rpow_neg_half_bounds hp
  exact ⟨sub_pos.mpr hlt1, sub_lt_self 1 hpos⟩

lemma euler_factor_bounds_of_prime {p : ℕ} (hp : Nat.Prime p) :
    0 < 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) ∧ 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
  obtain ⟨hpos, hlt1⟩ := prime_rpow_neg_half_bounds_of_prime hp
  exact ⟨sub_pos.mpr hlt1, sub_lt_self 1 hpos⟩

lemma prod_euler_factors_pos :
    0 < ∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
  Finset.prod_pos (fun _ hp => (euler_factor_bounds hp).1)

lemma prod_euler_factors_lt_one :
    ∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) < 1 := by
  have h2 := euler_factor_bounds (by decide : (2 : ℕ) ∈ R)
  have h3 := euler_factor_bounds (by decide : (3 : ℕ) ∈ R)
  have h5 := euler_factor_bounds (by decide : (5 : ℕ) ∈ R)
  have h7 := euler_factor_bounds (by decide : (7 : ℕ) ∈ R)
  have h11 := euler_factor_bounds (by decide : (11 : ℕ) ∈ R)
  have h13 := euler_factor_bounds (by decide : (13 : ℕ) ∈ R)
  have hprod :
      ∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) =
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (7 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (11 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (13 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simp [R, mul_assoc]
  rw [hprod]
  have m1 : (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ))) < 1 := by
    have t := mul_lt_mul' (le_of_lt h2.2) h3.2 (le_of_lt h3.1) (by norm_num : (0 : ℝ) < 1)
    simpa using t
  have m2 :
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ))) < 1 := by
    have t := mul_lt_mul' (le_of_lt m1) h5.2 (le_of_lt h5.1) (by norm_num : (0 : ℝ) < 1)
    simpa using t
  have m3 :
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (7 : ℝ) ^ (-(1 / 2 : ℝ))) < 1 := by
    have t := mul_lt_mul' (le_of_lt m2) h7.2 (le_of_lt h7.1) (by norm_num : (0 : ℝ) < 1)
    simpa using t
  have m4 :
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (7 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (11 : ℝ) ^ (-(1 / 2 : ℝ))) < 1 := by
    have t := mul_lt_mul' (le_of_lt m3) h11.2 (le_of_lt h11.1) (by norm_num : (0 : ℝ) < 1)
    simpa using t
  have m5 :
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (7 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 - (11 : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (13 : ℝ) ^ (-(1 / 2 : ℝ))) < 1 := by
    have t := mul_lt_mul' (le_of_lt m4) h13.2 (le_of_lt h13.1) (by norm_num : (0 : ℝ) < 1)
    simpa using t
  simpa [mul_assoc] using m5

theorem eulerAttenuation_bounds :
    0 < eulerAttenuation ∧ eulerAttenuation < 1 := by
  unfold eulerAttenuation
  exact ⟨sub_pos.mpr prod_euler_factors_lt_one, sub_lt_self 1 prod_euler_factors_pos⟩

private lemma tail_prod_le_one {T : Finset ℕ} (hPrime : ∀ p ∈ T, Nat.Prime p) :
    ∏ p ∈ T, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hPrimeS : ∀ p ∈ s, Nat.Prime p := fun p hp => hPrime p (Finset.mem_insert_of_mem hp)
    have ihS : ∏ p ∈ s, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 := ih hPrimeS
    have hBoundsA := euler_factor_bounds_of_prime (hPrime a (Finset.mem_insert_self a s))
    have hPosTail : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
      Finset.prod_nonneg (fun p hp => le_of_lt (euler_factor_bounds_of_prime (hPrimeS p hp)).1)
    have hMulLe :
        (1 - (a : ℝ) ^ (-(1 / 2 : ℝ))) * ∏ p ∈ s, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          1 * ∏ p ∈ s, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_of_lt hBoundsA.2) hPosTail
    linarith

theorem eulerAttenuationOn_nonneg_and_lt_one {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, Nat.Prime p) :
    0 ≤ eulerAttenuationOn S ∧ eulerAttenuationOn S < 1 := by
  unfold eulerAttenuationOn
  have hProdPos : 0 < ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
    Finset.prod_pos (fun p hp => (euler_factor_bounds_of_prime (hPrime p hp)).1)
  have hProdLe : ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 := tail_prod_le_one hPrime
  exact ⟨sub_nonneg.mpr hProdLe, sub_lt_self 1 hProdPos⟩

lemma E_LEFM_on_sdiff {S : Finset ℕ} (hSub : R ⊆ S) (s : ℂ) :
    E_LEFM_on S s =
      E_LEFM s * ∏ p ∈ S \ R, (1 - (p : ℂ) ^ (-s))⁻¹ := by
  unfold E_LEFM_on E_LEFM
  rw [← Finset.prod_sdiff hSub]
  exact mul_comm _ _

lemma E_LEFM_on_union_after13 (N : ℕ) (s : ℂ) :
    E_LEFM_on (R ∪ primesAfter13UpTo N) s =
      E_LEFM s * E_LEFM_on (primesAfter13UpTo N) s := by
  unfold E_LEFM_on E_LEFM
  exact Finset.prod_union (disjoint_R_primesAfter13UpTo N)

theorem E_LEFM_selective_factorization {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) (s : ℂ) :
    E_LEFM_on (selectiveKernel A) s =
      E_LEFM s * E_LEFM_on A s := by
  unfold selectiveKernel E_LEFM_on E_LEFM
  exact Finset.prod_union (disjoint_R_selective hSel)

theorem E_LEFM_on_primesUpTo_after13 {N : ℕ} (hN : 13 ≤ N) (s : ℂ) :
    E_LEFM_on (primesUpTo N) s =
      E_LEFM s * E_LEFM_on (primesAfter13UpTo N) s := by
  rw [primesUpTo_eq_R_union_after13 hN]
  exact E_LEFM_on_union_after13 N s

theorem eulerAttenuationOn_mono_of_subset {S : Finset ℕ} (hSub : R ⊆ S)
    (hPrime : ∀ p ∈ S, Nat.Prime p) :
    eulerAttenuation ≤ eulerAttenuationOn S := by
  unfold eulerAttenuation eulerAttenuationOn
  have hTailLeOne : ∏ p ∈ S \ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 :=
    tail_prod_le_one (fun p hp => hPrime p (Finset.mem_sdiff.mp hp).1)
  have hProdLe :
      ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        ∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [← Finset.prod_sdiff hSub]
    have hPosR : 0 < ∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) := prod_euler_factors_pos
    simpa [mul_comm] using mul_le_of_le_one_left (le_of_lt hPosR) hTailLeOne
  linarith

theorem eulerAttenuation_selective_bounds {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) :
    0 < eulerAttenuation ∧
      eulerAttenuation ≤ eulerAttenuationOn (selectiveKernel A) ∧
      eulerAttenuationOn (selectiveKernel A) < 1 := by
  refine ⟨eulerAttenuation_bounds.1, ?_, ?_⟩
  · exact eulerAttenuationOn_mono_of_subset (R_subset_selectiveKernel A) (selectiveKernel_prime hSel)
  · exact (eulerAttenuationOn_nonneg_and_lt_one (selectiveKernel_prime hSel)).2

theorem eulerAttenuation_selective_mono {N : ℕ} {A₁ A₂ : Finset ℕ}
    (hSel₂ : SelectivePost13Bootstrap N A₂) (hSubA : A₁ ⊆ A₂) :
    eulerAttenuationOn (selectiveKernel A₁) ≤ eulerAttenuationOn (selectiveKernel A₂) := by
  unfold eulerAttenuationOn
  have hSubK : selectiveKernel A₁ ⊆ selectiveKernel A₂ :=
    Finset.union_subset_union_right hSubA
  have hTailLeOne :
      ∏ p ∈ selectiveKernel A₂ \ selectiveKernel A₁, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 :=
    tail_prod_le_one (fun p hp => selectiveKernel_prime hSel₂ _ (Finset.mem_sdiff.mp hp).1)
  have hPosK₁ : 0 < ∏ p ∈ selectiveKernel A₁, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine Finset.prod_pos (fun p hp => ?_)
    exact (euler_factor_bounds_of_prime (selectiveKernel_prime hSel₂ _ (hSubK hp))).1
  have hProdLe :
      ∏ p ∈ selectiveKernel A₂, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        ∏ p ∈ selectiveKernel A₁, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [← Finset.prod_sdiff hSubK]
    simpa [mul_comm] using mul_le_of_le_one_left (le_of_lt hPosK₁) hTailLeOne
  linarith

theorem eulerAttenuationOn_primesUpTo_mono {N : ℕ} (hSub : R ⊆ primesUpTo N) :
    eulerAttenuation ≤ eulerAttenuationOn (primesUpTo N) :=
  eulerAttenuationOn_mono_of_subset hSub (fun _ hp => mem_primesUpTo_prime hp)

theorem eulerAttenuationOn_primesUpTo_ge_13 {N : ℕ} (hN : 13 ≤ N) :
    eulerAttenuation ≤ eulerAttenuationOn (primesUpTo N) := by
  apply eulerAttenuationOn_primesUpTo_mono
  have hEq : primesUpTo N = R ∪ primesAfter13UpTo N := primesUpTo_eq_R_union_after13 hN
  rw [hEq]
  exact Finset.subset_union_left

lemma local_factor_ne_zero_of_unitaryBalance {s : ℂ} (hBal : UnitaryBalanceOnR s)
    {p : ℕ} (hp : p ∈ R) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro hZero
  have hEq : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hZero).symm
  have hNorm : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [hEq, norm_one]
  rw [hBal p hp] at hNorm
  exact ne_of_lt (prime_rpow_neg_half_bounds hp).2 hNorm

lemma local_factor_ne_zero_of_unitaryBalanceOn {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, Nat.Prime p) {s : ℂ} (hBal : UnitaryBalanceOn S s)
    {p : ℕ} (hp : p ∈ S) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro hZero
  have hEq : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hZero).symm
  have hNorm : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [hEq, norm_one]
  rw [hBal p hp] at hNorm
  exact ne_of_lt (prime_rpow_neg_half_bounds_of_prime (hPrime p hp)).2 hNorm

theorem E_LEFM_ne_zero_of_unitaryBalance {s : ℂ} (hBal : UnitaryBalanceOnR s) :
    E_LEFM s ≠ 0 := by
  unfold E_LEFM
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact inv_ne_zero (local_factor_ne_zero_of_unitaryBalance hBal hp)

theorem E_LEFM_on_ne_zero_of_unitaryBalance {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, Nat.Prime p) {s : ℂ} (hBal : UnitaryBalanceOn S s) :
    E_LEFM_on S s ≠ 0 := by
  unfold E_LEFM_on
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact inv_ne_zero (local_factor_ne_zero_of_unitaryBalanceOn hPrime hBal hp)

theorem E_LEFM_selective_ne_zero {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) {s : ℂ}
    (hBal : UnitaryBalanceOn (selectiveKernel A) s) :
    E_LEFM_on (selectiveKernel A) s ≠ 0 :=
  E_LEFM_on_ne_zero_of_unitaryBalance (selectiveKernel_prime hSel) hBal

lemma E_LEFM_ne_zero_iff_factors_ne_zero (s : ℂ) :
    E_LEFM s ≠ 0 ↔ ∀ p ∈ R, 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  unfold E_LEFM
  simp [Finset.prod_ne_zero_iff]

lemma norm_E_LEFM (s : ℂ) :
    ‖E_LEFM s‖ = ∏ p ∈ R, ‖1 - (p : ℂ) ^ (-s)‖⁻¹ := by
  unfold E_LEFM
  rw [norm_prod]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  exact norm_inv _

lemma norm_E_LEFM_on (S : Finset ℕ) (s : ℂ) :
    ‖E_LEFM_on S s‖ = ∏ p ∈ S, ‖1 - (p : ℂ) ^ (-s)‖⁻¹ := by
  unfold E_LEFM_on
  rw [norm_prod]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  exact norm_inv _

lemma factor_inv_norm_le {s : ℂ} (hBal : UnitaryBalanceOnR s) {p : ℕ} (hp : p ∈ R) :
    ‖1 - (p : ℂ) ^ (-s)‖⁻¹ ≤ (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  have hFactorPos : 0 < 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) := (euler_factor_bounds hp).1
  refine inv_anti₀ hFactorPos ?_
  calc
    1 - (p : ℝ) ^ (-(1 / 2 : ℝ))
        = ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-s)‖ := by rw [norm_one, hBal p hp]
    _ ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ := norm_sub_norm_le _ _

lemma factor_inv_norm_on_le {S : Finset ℕ} (hPrime : ∀ p ∈ S, Nat.Prime p)
    {s : ℂ} (hBal : UnitaryBalanceOn S s) {p : ℕ} (hp : p ∈ S) :
    ‖1 - (p : ℂ) ^ (-s)‖⁻¹ ≤ (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  have hFactorPos : 0 < 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (euler_factor_bounds_of_prime (hPrime p hp)).1
  refine inv_anti₀ hFactorPos ?_
  calc
    1 - (p : ℝ) ^ (-(1 / 2 : ℝ))
        = ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-s)‖ := by rw [norm_one, hBal p hp]
    _ ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ := norm_sub_norm_le _ _

private lemma prod_factor_inv_norm_on_le {T : Finset ℕ}
    (hPrime : ∀ p ∈ T, Nat.Prime p) {s : ℂ} (hBal : UnitaryBalanceOn T s) :
    (∏ p ∈ T, ‖1 - (p : ℂ) ^ (-s)‖⁻¹) ≤
      ∏ p ∈ T, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  induction T using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hPrimeT : ∀ p ∈ t, Nat.Prime p := fun p hp => hPrime p (Finset.mem_insert_of_mem hp)
    have hBalT : UnitaryBalanceOn t s := fun p hp => hBal p (Finset.mem_insert_of_mem hp)
    have ihT :
        (∏ p ∈ t, ‖1 - (p : ℂ) ^ (-s)‖⁻¹) ≤
          ∏ p ∈ t, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
      ih hPrimeT hBalT
    have bA :
        ‖1 - (a : ℂ) ^ (-s)‖⁻¹ ≤ (1 - (a : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
      factor_inv_norm_on_le hPrime hBal (Finset.mem_insert_self a t)
    have rA : 0 ≤ (1 - (a : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := inv_nonneg.mpr
      (le_of_lt (euler_factor_bounds_of_prime (hPrime a (Finset.mem_insert_self a t))).1)
    have step1 :
        ‖1 - (a : ℂ) ^ (-s)‖⁻¹ * (∏ p ∈ t, ‖1 - (p : ℂ) ^ (-s)‖⁻¹) ≤
          (1 - (a : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (∏ p ∈ t, ‖1 - (p : ℂ) ^ (-s)‖⁻¹) :=
      mul_le_mul_of_nonneg_right bA (Finset.prod_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)))
    have step2 :
        (1 - (a : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (∏ p ∈ t, ‖1 - (p : ℂ) ^ (-s)‖⁻¹) ≤
          (1 - (a : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * ∏ p ∈ t, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
      mul_le_mul_of_nonneg_left ihT rA
    exact le_trans step1 step2

theorem norm_E_LEFM_on_le {S : Finset ℕ} (hPrime : ∀ p ∈ S, Nat.Prime p)
    {s : ℂ} (hBal : UnitaryBalanceOn S s) :
    ‖E_LEFM_on S s‖ ≤ (1 - eulerAttenuationOn S)⁻¹ := by
  have h1 : (1 - eulerAttenuationOn S)⁻¹ =
      (∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))))⁻¹ := by
    have hsub : 1 - eulerAttenuationOn S = ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
      unfold eulerAttenuationOn
      ring
    rw [hsub]
  rw [norm_E_LEFM_on, h1, ← Finset.prod_inv_distrib]
  exact prod_factor_inv_norm_on_le hPrime hBal

theorem norm_E_LEFM_selective_le {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) {s : ℂ}
    (hBal : UnitaryBalanceOn (selectiveKernel A) s) :
    ‖E_LEFM_on (selectiveKernel A) s‖ ≤ (1 - eulerAttenuationOn (selectiveKernel A))⁻¹ :=
  norm_E_LEFM_on_le (selectiveKernel_prime hSel) hBal

theorem norm_E_LEFM_le_inv_one_sub_eulerAttenuation {s : ℂ}
    (hBal : UnitaryBalanceOnR s) :
    ‖E_LEFM s‖ ≤ (1 - eulerAttenuation)⁻¹ := by
  have h1 : (1 - eulerAttenuation)⁻¹ = (∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))))⁻¹ := by
    have hsub : 1 - eulerAttenuation = ∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
      unfold eulerAttenuation
      ring
    rw [hsub]
  rw [norm_E_LEFM, h1]
  have b2 := factor_inv_norm_le hBal (by decide : (2 : ℕ) ∈ R)
  have b3 := factor_inv_norm_le hBal (by decide : (3 : ℕ) ∈ R)
  have b5 := factor_inv_norm_le hBal (by decide : (5 : ℕ) ∈ R)
  have b7 := factor_inv_norm_le hBal (by decide : (7 : ℕ) ∈ R)
  have b11 := factor_inv_norm_le hBal (by decide : (11 : ℕ) ∈ R)
  have b13 := factor_inv_norm_le hBal (by decide : (13 : ℕ) ∈ R)
  have n2 : 0 ≤ ‖1 - ((2 : ℕ) : ℂ) ^ (-s)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have n3 : 0 ≤ ‖1 - ((3 : ℕ) : ℂ) ^ (-s)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have n5 : 0 ≤ ‖1 - ((5 : ℕ) : ℂ) ^ (-s)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have n7 : 0 ≤ ‖1 - ((7 : ℕ) : ℂ) ^ (-s)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have n11 : 0 ≤ ‖1 - ((11 : ℕ) : ℂ) ^ (-s)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have n13 : 0 ≤ ‖1 - ((13 : ℕ) : ℂ) ^ (-s)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have p23 :
      ‖1 - ((2 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((3 : ℕ) : ℂ) ^ (-s)‖⁻¹ ≤
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
    mul_le_mul b2 b3 n3 (le_trans n2 b2)
  have p235 :
      ‖1 - ((2 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((3 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((5 : ℕ) : ℂ) ^ (-s)‖⁻¹ ≤
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
    mul_le_mul p23 b5 n5 (le_trans (mul_nonneg n2 n3) p23)
  have p2357 :
      ‖1 - ((2 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((3 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((5 : ℕ) : ℂ) ^ (-s)‖⁻¹ *
        ‖1 - ((7 : ℕ) : ℂ) ^ (-s)‖⁻¹ ≤
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (7 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
    mul_le_mul p235 b7 n7 (le_trans (mul_nonneg (mul_nonneg n2 n3) n5) p235)
  have p235711 :
      ‖1 - ((2 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((3 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((5 : ℕ) : ℂ) ^ (-s)‖⁻¹ *
        ‖1 - ((7 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((11 : ℕ) : ℂ) ^ (-s)‖⁻¹ ≤
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (7 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (1 - (11 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
    mul_le_mul p2357 b11 n11
      (le_trans (mul_nonneg (mul_nonneg (mul_nonneg n2 n3) n5) n7) p2357)
  have pAll :
      ‖1 - ((2 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((3 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((5 : ℕ) : ℂ) ^ (-s)‖⁻¹ *
        ‖1 - ((7 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((11 : ℕ) : ℂ) ^ (-s)‖⁻¹ *
        ‖1 - ((13 : ℕ) : ℂ) ^ (-s)‖⁻¹ ≤
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (7 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (1 - (11 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (13 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
    mul_le_mul p235711 b13 n13
      (le_trans (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg n2 n3) n5) n7) n11) p235711)
  have hLHS :
      (∏ p ∈ R, ‖1 - (p : ℂ) ^ (-s)‖⁻¹) =
        ‖1 - ((2 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((3 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((5 : ℕ) : ℂ) ^ (-s)‖⁻¹ *
          ‖1 - ((7 : ℕ) : ℂ) ^ (-s)‖⁻¹ * ‖1 - ((11 : ℕ) : ℂ) ^ (-s)‖⁻¹ *
          ‖1 - ((13 : ℕ) : ℂ) ^ (-s)‖⁻¹ := by
    simp [R] <;> ring
  have hRHS :
      (∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) =
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (1 - (5 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (7 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (1 - (11 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (13 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    simp [R] <;> ring
  rw [hLHS, ← Finset.prod_inv_distrib, hRHS]
  exact pAll

def SpectralTrapBridge : Prop :=
  ∀ s : ℂ,
    riemannZeta s = 0 →
    (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) →
    s ≠ 1 →
    UnitaryBalanceOnR s

theorem riemannHypothesis_of_spectralTrapBridge (hBridge : SpectralTrapBridge) :
    RiemannHypothesis := by
  intro s hZero hTrivial hOne
  exact (unitaryBalanceOnR_iff_re_eq_half s).mp (hBridge s hZero hTrivial hOne)

/-! ## Consequences for the LEFM kernel, assuming `RiemannHypothesis`

These seven theorems are statements about `E_LEFM` and the critical line. They
are NOT the classical consequences of RH found in the literature (prime
counting, prime gaps, Mobius bounds, GRH for Dirichlet L-functions, and so on).
Nothing about Dirichlet characters is formalized in this file.
-/

theorem zeta_zero_re_eq_half (hRH : RiemannHypothesis) {s : ℂ}
    (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hOne : s ≠ 1) :
    s.re = 1 / 2 :=
  hRH s hZero hNotTriv hOne

theorem zeta_zero_unitaryBalanceOnR (hRH : RiemannHypothesis) {s : ℂ}
    (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hOne : s ≠ 1) :
    UnitaryBalanceOnR s :=
  (unitaryBalanceOnR_iff_re_eq_half s).mpr
    (zeta_zero_re_eq_half hRH hZero hNotTriv hOne)

theorem E_LEFM_ne_zero_at_zeta_zero (hRH : RiemannHypothesis) {s : ℂ}
    (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hOne : s ≠ 1) :
    E_LEFM s ≠ 0 :=
  E_LEFM_ne_zero_of_unitaryBalance
    (zeta_zero_unitaryBalanceOnR hRH hZero hNotTriv hOne)

theorem norm_E_LEFM_bounded_at_zeta_zero (hRH : RiemannHypothesis) {s : ℂ}
    (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hOne : s ≠ 1) :
    ‖E_LEFM s‖ ≤ (1 - eulerAttenuation)⁻¹ :=
  norm_E_LEFM_le_inv_one_sub_eulerAttenuation
    (zeta_zero_unitaryBalanceOnR hRH hZero hNotTriv hOne)

theorem local_factors_ne_zero_at_zeta_zero (hRH : RiemannHypothesis) {s : ℂ}
    (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hOne : s ≠ 1) :
    ∀ p ∈ R, 1 - (p : ℂ) ^ (-s) ≠ 0 :=
  (E_LEFM_ne_zero_iff_factors_ne_zero s).mp
    (E_LEFM_ne_zero_at_zeta_zero hRH hZero hNotTriv hOne)

theorem no_zeta_zero_re_gt_half (hRH : RiemannHypothesis) {s : ℂ}
    (hZero : riemannZeta s = 0) (hOne : s ≠ 1) (hsGt : 1 / 2 < s.re) :
    False := by
  have hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have hre : s.re = -2 * ((n : ℝ) + 1) := by
      rw [hn]
      simp [Complex.mul_re] <;> ring
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hEq := zeta_zero_re_eq_half hRH hZero hNotTriv hOne
  linarith

theorem rh_and_attenuation_bounds (hRH : RiemannHypothesis) :
    RiemannHypothesis ∧ (0 < eulerAttenuation ∧ eulerAttenuation < 1) :=
  ⟨hRH, eulerAttenuation_bounds⟩

/-! ## Euler-Product Bridge to ζ (unconditional, `1 < Re s`) -/

open Filter Topology

lemma primesUpTo_eq_primesBelow (N : ℕ) : primesUpTo N = (N + 1).primesBelow := by
  ext p
  simp only [primesUpTo, Nat.primesBelow, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpN⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp⟩

theorem E_LEFM_on_primesBelow_tendsto_zeta {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => E_LEFM_on n.primesBelow s) atTop (𝓝 (riemannZeta s)) := by
  unfold E_LEFM_on
  exact riemannZeta_eulerProduct hs

theorem E_LEFM_on_primesUpTo_tendsto_zeta {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => E_LEFM_on (primesUpTo N) s) atTop (𝓝 (riemannZeta s)) := by
  have h := (E_LEFM_on_primesBelow_tendsto_zeta hs).comp (tendsto_add_atTop_nat 1)
  refine h.congr (fun N => ?_)
  rw [primesUpTo_eq_primesBelow]
  rfl

lemma local_factor_ne_zero_of_re_pos {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 0 < s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro hZero
  have hEq : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hZero).symm
  have hNorm : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [hEq, norm_one]
  rw [norm_prime_cpow_neg hp.pos s] at hNorm
  have hlt : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.one_lt) (by linarith)
  exact ne_of_lt hlt hNorm

theorem E_LEFM_on_ne_zero_of_re_pos {S : Finset ℕ} (hPrime : ∀ p ∈ S, Nat.Prime p)
    {s : ℂ} (hs : 0 < s.re) :
    E_LEFM_on S s ≠ 0 := by
  unfold E_LEFM_on
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact inv_ne_zero (local_factor_ne_zero_of_re_pos (hPrime p hp) hs)

theorem E_LEFM_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : E_LEFM s ≠ 0 := by
  rw [← E_LEFM_on_R_eq]
  exact E_LEFM_on_ne_zero_of_re_pos (fun p hp => mem_R_prime hp) hs

/-- The post-13 tail converges to `ζ(s) / E_LEFM(s)`: ζ factors through the anchor kernel. -/
theorem E_LEFM_tail_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => E_LEFM_on (primesAfter13UpTo N) s) atTop
      (𝓝 (riemannZeta s / E_LEFM s)) := by
  have hE : E_LEFM s ≠ 0 := E_LEFM_ne_zero_of_re_pos (by linarith)
  have h := (E_LEFM_on_primesUpTo_tendsto_zeta hs).div_const (E_LEFM s)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 13] with N hN
  rw [E_LEFM_on_primesUpTo_after13 hN]
  field_simp

/-! ## Laplace Layer: `p^{-s}` is the Laplace kernel `e^{-s t}` at `t = log p` -/

lemma prime_cpow_neg_eq_laplace {p : ℕ} (hp : 0 < p) (s : ℂ) :
    (p : ℂ) ^ (-s) = Complex.exp (-s * ((Real.log p : ℝ) : ℂ)) := by
  have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hne]
  congr 1
  rw [Complex.natCast_log]
  ring

/-! ## Fourier Layer: Laplace kernel = real damping × unit-modulus Fourier phase -/

lemma laplace_kernel_split (s : ℂ) (L : ℝ) :
    Complex.exp (-s * (L : ℂ)) =
      ((Real.exp (-s.re * L) : ℝ) : ℂ) * Complex.exp (((-(s.im * L) : ℝ) : ℂ) * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

lemma fourier_phase_norm_one (x : ℝ) : ‖Complex.exp ((x : ℂ) * I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

theorem critical_line_fourier_split {p : ℕ} (hp : 0 < p) {s : ℂ} (hRe : s.re = 1 / 2) :
    (p : ℂ) ^ (-s) =
      (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((-(s.im * Real.log p) : ℝ) : ℂ) * I) := by
  rw [prime_cpow_neg_eq_laplace hp, laplace_kernel_split, hRe]
  have hExp : Real.exp (-(1 / 2 : ℝ) * Real.log p) = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hp)]
    congr 1
    ring
  rw [hExp]

/-! ## Mellin Layer: `p^{-s}` is the Mellin multiplier of dilation by `p` -/

theorem mellin_prime_dilation (f : ℝ → ℂ) (s : ℂ) {p : ℕ} (hp : 0 < p) :
    mellin (fun t => f ((p : ℝ) * t)) s = (p : ℂ) ^ (-s) • mellin f s := by
  have h := mellin_comp_mul_left f s (a := (p : ℝ)) (Nat.cast_pos.mpr hp)
  rw [Complex.ofReal_natCast] at h
  exact h

/-- Each local Euler factor `1 - p^{-s}` is the Mellin symbol of `f(t) - f(p t)`. -/
theorem mellin_euler_local_factor (f : ℝ → ℂ) (s : ℂ) {p : ℕ} (hp : 0 < p) :
    mellin f s - mellin (fun t => f ((p : ℝ) * t)) s = (1 - (p : ℂ) ^ (-s)) * mellin f s := by
  rw [mellin_prime_dilation f s hp, smul_eq_mul, sub_mul, one_mul]

/-! ## AST Operator: blended LEFM gain (`AST_BLEND = α`) -/

/-- AST gain: convex blend of identity and the LEFM kernel on prime set `S`. -/
noncomputable def ASTGain (α : ℝ) (S : Finset ℕ) (s : ℂ) : ℂ :=
  ((1 - α : ℝ) : ℂ) + ((α : ℝ) : ℂ) * E_LEFM_on S s

theorem ASTGain_zero (S : Finset ℕ) (s : ℂ) : ASTGain 0 S s = 1 := by
  simp [ASTGain]

theorem ASTGain_one (S : Finset ℕ) (s : ℂ) : ASTGain 1 S s = E_LEFM_on S s := by
  simp [ASTGain]

theorem norm_ASTGain_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, Nat.Prime p) {s : ℂ} (hBal : UnitaryBalanceOn S s) :
    ‖ASTGain α S s‖ ≤ (1 - α) + α * (1 - eulerAttenuationOn S)⁻¹ := by
  unfold ASTGain
  have hA : ‖((1 - α : ℝ) : ℂ)‖ = 1 - α := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hB : ‖((α : ℝ) : ℂ)‖ = α := by
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
  have hE := norm_E_LEFM_on_le hPrime hBal
  calc ‖((1 - α : ℝ) : ℂ) + ((α : ℝ) : ℂ) * E_LEFM_on S s‖
      ≤ ‖((1 - α : ℝ) : ℂ)‖ + ‖((α : ℝ) : ℂ) * E_LEFM_on S s‖ := norm_add_le _ _
    _ = (1 - α) + α * ‖E_LEFM_on S s‖ := by rw [norm_mul, hA, hB]
    _ ≤ (1 - α) + α * (1 - eulerAttenuationOn S)⁻¹ := by
        have hMul := mul_le_mul_of_nonneg_left hE h0
        linarith

theorem norm_ASTGain_quarter_selective {N : ℕ} {A : Finset ℕ}
    (hSel : SelectivePost13Bootstrap N A) {s : ℂ}
    (hBal : UnitaryBalanceOn (selectiveKernel A) s) :
    ‖ASTGain (1 / 4) (selectiveKernel A) s‖ ≤
      (1 - 1 / 4) + 1 / 4 * (1 - eulerAttenuationOn (selectiveKernel A))⁻¹ :=
  norm_ASTGain_le (by norm_num) (by norm_num) (selectiveKernel_prime hSel) hBal

/-- As the prime cutoff grows, the AST gain converges to `(1 - α) + α ζ(s)`. -/
theorem ASTGain_primesUpTo_tendsto {α : ℝ} {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ASTGain α (primesUpTo N) s) atTop
      (𝓝 (((1 - α : ℝ) : ℂ) + ((α : ℝ) : ℂ) * riemannZeta s)) := by
  unfold ASTGain
  exact ((E_LEFM_on_primesUpTo_tendsto_zeta hs).const_mul _).const_add _

/-! ## Critical-Strip Layer (unconditional)

Where the nontrivial zeros of ζ can lie, from Mathlib's non-vanishing on
`Re s ≥ 1` and the functional equation, and the exact point at which the
Riemann Hypothesis begins. Nothing in this section assumes RH.
-/

/-- A zero of ζ with `Re s ≤ 0` is a trivial zero `-2(n + 1)`. -/
theorem zeta_zero_re_nonpos_trivial {s : ℂ} (hZero : riemannZeta s = 0) (hRe : s.re ≤ 0) :
    ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
  have hsne0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hZero
    norm_num at hZero
  have htRe : 1 ≤ (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have htNeg : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    have h' := congrArg Complex.re h
    simp at h'
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have htOne : (1 - s) ≠ 1 := by
    intro h
    apply hsne0
    linear_combination -h
  have hFE := riemannZeta_one_sub htNeg htOne
  rw [sub_sub_cancel, hZero] at hFE
  have h0 := hFE.symm
  simp only [mul_eq_zero] at h0
  rcases h0 with (((h2 | hp) | hg) | hc) | hz
  · norm_num at h2
  · exact absurd ((Complex.cpow_eq_zero_iff _ _).mp hp).1
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  · exact absurd hg (Complex.Gamma_ne_zero htNeg)
  · rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : ((Real.pi : ℝ) : ℂ) * (1 - s) = ((Real.pi : ℝ) : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination 2 * hk
    have h3 := mul_left_cancel₀ hpi h2
    have hs : s = -2 * (k : ℂ) := by
      linear_combination -h3
    have hkre := congrArg Complex.re hs
    simp at hkre
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
    have hkne : k ≠ 0 := by
      rintro rfl
      apply hsne0
      rw [hs]
      simp
    have hkz : (0 : ℤ) ≤ k := by exact_mod_cast hk0
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ k - 1 by omega)
    refine ⟨m, ?_⟩
    have hkm : (k : ℂ) = (m : ℂ) + 1 := by
      have h' := congrArg (fun z : ℤ => (z : ℂ)) hm
      push_cast at h'
      linear_combination h'
    rw [hs, hkm]
  · exact absurd hz (riemannZeta_ne_zero_of_one_le_re htRe)

/-- Every nontrivial zero has positive real part. -/
theorem nontrivial_zero_re_pos {s : ℂ} (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) : 0 < s.re := by
  by_contra h
  push_neg at h
  exact hNotTriv (zeta_zero_re_nonpos_trivial hZero h)

/-- Every zero of ζ has real part less than `1`. -/
theorem nontrivial_zero_re_lt_one {s : ℂ} (hZero : riemannZeta s = 0) : s.re < 1 := by
  by_contra h
  push_neg at h
  exact riemannZeta_ne_zero_of_one_le_re h hZero

/-- The nontrivial zeros lie in the critical strip `0 < Re s < 1`. -/
theorem nontrivial_zero_mem_critical_strip {s : ℂ} (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) : 0 < s.re ∧ s.re < 1 :=
  ⟨nontrivial_zero_re_pos hZero hNotTriv, nontrivial_zero_re_lt_one hZero⟩

/-- Symmetry: if `ρ` is a nontrivial zero, `1 - ρ` is a zero. -/
theorem zeta_zero_one_sub {s : ℂ} (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) : riemannZeta (1 - s) = 0 := by
  have hpos := nontrivial_zero_re_pos hZero hNotTriv
  have hlt := nontrivial_zero_re_lt_one hZero
  have hNeg : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h
    have h' := congrArg Complex.re h
    simp at h'
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hOne : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hlt
    exact lt_irrefl 1 hlt
  rw [riemannZeta_one_sub hNeg hOne, hZero, mul_zero]

/-- The reflected zero `1 - ρ` is again nontrivial. -/
theorem one_sub_not_trivial {s : ℂ} (hZero : riemannZeta s = 0)
    (hNotTriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) :
    ¬ ∃ n : ℕ, 1 - s = -2 * ((n : ℂ) + 1) := by
  have hlt := nontrivial_zero_re_lt_one hZero
  rintro ⟨n, hn⟩
  have h' := congrArg Complex.re hn
  simp at h'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- RH is equivalent to: no nontrivial zero has real part greater than `1/2`. -/
theorem riemannHypothesis_iff_no_zero_re_gt_half :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s.re ≤ 1 / 2 := by
  constructor
  · intro hRH s hZero hNotTriv
    have hOne : s ≠ 1 := by
      intro h
      have hlt := nontrivial_zero_re_lt_one hZero
      rw [h, Complex.one_re] at hlt
      exact lt_irrefl 1 hlt
    exact le_of_eq (hRH s hZero hNotTriv hOne)
  · intro h s hZero hNotTriv _
    have h1 := h s hZero hNotTriv
    have h2 := h (1 - s) (zeta_zero_one_sub hZero hNotTriv) (one_sub_not_trivial hZero hNotTriv)
    rw [Complex.sub_re, Complex.one_re] at h2
    exact le_antisymm h1 (by linarith)

/-- The spectral-trap bridge on the anchor kernel `R` is exactly RH. -/
theorem spectralTrapBridge_iff_riemannHypothesis : SpectralTrapBridge ↔ RiemannHypothesis := by
  constructor
  · exact riemannHypothesis_of_spectralTrapBridge
  · intro hRH s hZero hNotTriv hOne
    exact (unitaryBalanceOnR_iff_re_eq_half s).mpr (hRH s hZero hNotTriv hOne)

/-- The bridge on `R` holds iff no nontrivial zero lies right of the critical line. -/
theorem spectralTrapBridge_iff_no_zero_re_gt_half :
    SpectralTrapBridge ↔
      ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s.re ≤ 1 / 2 :=
  spectralTrapBridge_iff_riemannHypothesis.trans riemannHypothesis_iff_no_zero_re_gt_half

/-! ## Green-Tao singular series: factorization through the finite Euler product

The quantitative Green-Tao theorem (Green-Tao-Ziegler, *Linear equations in
primes*, Annals 171 (2010)) counts `k`-term APs of primes up to `N` as
`S k / (2 (k-1)) * N^2 / (log N)^k`, with `S k = prod_p beta p k` the
Hardy-Littlewood singular series. Each local density factors as

  `beta p k = arith p k * L1 p ^ (k - 1)`

where `L1 p = p/(p-1) = (1 - 1/p)` inverted is EXACTLY the local Euler factor of
`E_LEFM_on` at `s = 1`, and `arith p k` counts the residue classes an AP can
avoid mod `p`. Over any finite prime set (`prod_beta_eq`) the library's own
Euler product is therefore a factor of the Green-Tao density constant, to the
power `k - 1`.

The split is exact only over FINITE sets: as the set grows the arithmetic part
tends to 0 while the Euler product diverges (Mertens), and only the product
converges. Finite prime sets are exactly the domain of `E_LEFM_on`.

This does NOT prove Green-Tao (unconditional since 2004, not formalized here),
does NOT improve the constants, and does NOT detect arithmetic progressions
(that needs additive characters mod the common difference, which no fixed prime
kernel supplies). Green-Tao is also not a consequence of RH; nothing here is
conditional on it.

Checked numerically against a brute-force count over `(ZMod p)^2` for
`k = 3..8`, `p <= 40`, and the factorization for `k = 3..20`, `p <= 200`:
zero mismatches.
-/

namespace GreenTao

/-- Residue-counting factor: `1/p` when the progression degenerates mod `p`
(`p < k`), otherwise the density of admissible starting points. -/
def arith (p k : ℕ) : ℚ :=
  if p < k then 1 / (p : ℚ) else 1 - ((k : ℚ) - 1) / (p : ℚ)

/-- The local Euler factor of `E_LEFM_on` at `s = 1`: `(1 - 1/p)⁻¹ = p/(p-1)`. -/
def L1 (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

/-- Hardy-Littlewood local density of `k`-term APs modulo `p`. -/
def beta (p k : ℕ) : ℚ :=
  if p < k then
    (1 / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) ^ (k - 1)
  else
    (1 - ((k : ℚ) - 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) ^ (k - 1)

/-! ### The local factorization -/

/-- **The local identity.** Each Hardy-Littlewood local density is the
residue-counting factor times the `(k-1)`-st power of the Euler factor at
`s = 1`. -/
theorem beta_eq_arith_mul_L1 (p k : ℕ) : beta p k = arith p k * L1 p ^ (k - 1) := by
  unfold beta arith L1
  split_ifs <;> rfl

/-- **The product form.** Over any finite prime set, the Green-Tao local
densities factor into an arithmetic part and the `(k-1)`-st power of the finite
Euler product at `s = 1`. -/
theorem prod_beta_eq (S : Finset ℕ) (k : ℕ) :
    ∏ p ∈ S, beta p k = (∏ p ∈ S, arith p k) * (∏ p ∈ S, L1 p) ^ (k - 1) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => beta_eq_arith_mul_L1 p k

/-! ### Specialised to the LEFM prime kernel `R = {2, 3, 5, 7, 11, 13}` -/

/-- `∏ p ∈ R, beta p k`, the kernel's share of the singular series. -/
def kernelFactor (k : ℕ) : ℚ :=
  beta 2 k * beta 3 k * beta 5 k * beta 7 k * beta 11 k * beta 13 k

/-- `∏ p ∈ R, arith p k`. -/
def arithFactor (k : ℕ) : ℚ :=
  arith 2 k * arith 3 k * arith 5 k * arith 7 k * arith 11 k * arith 13 k

/-- `∏ p ∈ R, L1 p` — the finite Euler product over `R` at `s = 1`. -/
def L1Factor : ℚ := L1 2 * L1 3 * L1 5 * L1 7 * L1 11 * L1 13

theorem L1Factor_eq : L1Factor = 1001 / 192 := by
  norm_num [L1Factor, L1]

/-- **The factorization over `R`.** -/
theorem kernelFactor_factorization (k : ℕ) :
    kernelFactor k = arithFactor k * L1Factor ^ (k - 1) := by
  unfold kernelFactor arithFactor L1Factor
  rw [beta_eq_arith_mul_L1 2, beta_eq_arith_mul_L1 3, beta_eq_arith_mul_L1 5,
      beta_eq_arith_mul_L1 7, beta_eq_arith_mul_L1 11, beta_eq_arith_mul_L1 13]
  first
    | ring
    | (simp only [mul_pow]; ring)

/-- The factorization written out at `k = 3`, with every constant explicit. -/
theorem kernelFactor_three_factored :
    kernelFactor 3 = (9 / 182) * (1001 / 192) ^ 2 := by
  rw [kernelFactor_factorization, L1Factor_eq]
  norm_num [arithFactor, arith]

/-! ### Exact values -/

theorem arithFactor_three : arithFactor 3 = 9 / 182 := by norm_num [arithFactor, arith]
theorem arithFactor_four : arithFactor 4 = 64 / 3003 := by norm_num [arithFactor, arith]
theorem arithFactor_five : arithFactor 5 = 9 / 1430 := by norm_num [arithFactor, arith]

theorem kernelFactor_three : kernelFactor 3 = 11011 / 8192 := by
  norm_num [kernelFactor, beta]
theorem kernelFactor_four : kernelFactor 4 = 1002001 / 331776 := by
  norm_num [kernelFactor, beta]
theorem kernelFactor_five : kernelFactor 5 = 7021021007 / 1509949440 := by
  norm_num [kernelFactor, beta]
theorem kernelFactor_six : kernelFactor 6 = 1004006004001 / 81537269760 := by
  norm_num [kernelFactor, beta]
theorem kernelFactor_seven :
    kernelFactor 7 = 7035070070035007 / 300578991243264 := by
  norm_num [kernelFactor, beta]

theorem one_lt_kernelFactor_three : 1 < kernelFactor 3 := by
  rw [kernelFactor_three]; norm_num

theorem kernelFactor_mono_three_four : kernelFactor 3 < kernelFactor 4 := by
  rw [kernelFactor_three, kernelFactor_four]; norm_num

end GreenTao

end AST.LEFM
