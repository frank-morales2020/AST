import AST.GRHContinuation

/-!
# AST.LEFM — `ψ(x, χ) = O(x^{1/2+ε})` implies no zeros of `L(s, χ)` right of the line (version 16)

`ψ(n, χ) = Σ_{k ≤ n} χ(k) Λ(k)`. For `χ ≠ 1` there is no main term. Summation by parts, as in `RHPartialSum`
but with complex values: with `T(n) = F_χ(n) − ψ(n, χ)/√n`,

  `T(n + 1) = T(n) + ψ(n, χ) (1/√n − 1/√(n+1))`,

so `‖T(n)‖ ≤ ‖T(1)‖ + C n^ε log n`, hence `F_χ(n) = O(n^ε)`, hence `GRHRight χ`.
-/

namespace AST.LEFM.RH

variable {N : ℕ} [NeZero N]

/-- `ψ(n, χ) = Σ_{k ≤ n} χ(k) Λ(k)`. -/
noncomputable def psiChi (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, chiLam χ k

/-- `ψ(n, χ) = O_ε(n^{1/2+ε})` for every `ε > 0`. -/
def PsiChiBoundEps (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)

theorem sumChi_succ (χ : DirichletCharacter ℂ N) (n : ℕ) :
    sumChi χ (n + 1) = sumChi χ n + chiLam χ (n + 1) / ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) := by
  unfold sumChi coeffChi
  rw [Finset.sum_Icc_succ_top (by omega)]
  first
    | (push_cast; ring)
    | push_cast
    | simp only [Nat.cast_succ]
    | simp [Nat.cast_add]

theorem psiChi_succ (χ : DirichletCharacter ℂ N) (n : ℕ) :
    psiChi χ (n + 1) = psiChi χ n + chiLam χ (n + 1) := by
  unfold psiChi
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- One step of summation by parts, with complex values. -/
theorem TChi_succ (χ : DirichletCharacter ℂ N) (n : ℕ) :
    sumChi χ (n + 1) - psiChi χ (n + 1) / ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
      = (sumChi χ n - psiChi χ n / ((Real.sqrt n : ℝ) : ℂ))
        + psiChi χ n * (((1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1) : ℝ)) : ℂ) := by
  rw [sumChi_succ, psiChi_succ]
  first
    | (push_cast; ring)
    | (simp only [Nat.cast_succ, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]; ring)

/-- One summation-by-parts term, complex version of `step_term_le`. -/
theorem stepChi_term_le {C ε : ℝ} (hC : 0 ≤ C) (n : ℕ) (hn : 1 ≤ n) {P : ℂ}
    (hP : ‖P‖ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    ‖P * (((1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1) : ℝ)) : ℂ)‖
      ≤ C * (n : ℝ) ^ ε * (1 / ((n : ℝ) + 1)) := by
  have h := step_term_le (C := C) (ε := ε) hC n hn (E := ‖P‖) (by rw [abs_norm]; exact hP)
  rw [abs_mul, abs_norm] at h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- Summation by parts as an induction: `‖T(n)‖ ≤ ‖T(1)‖ + C n^ε log n`. -/
theorem TChi_bound (χ : DirichletCharacter ℂ N) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hP : ∀ n : ℕ, 1 ≤ n → ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) (n : ℕ) (hn : 1 ≤ n) :
    ‖sumChi χ n - psiChi χ n / ((Real.sqrt n : ℝ) : ℂ)‖
      ≤ ‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖ + C * (n : ℝ) ^ ε * Real.log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    first
      | simp
      | norm_num
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hstep := stepChi_term_le hC n hn (hP n hn)
    have hlog := log_succ_ge n hn
    have hpow : (n : ℝ) ^ ε ≤ ((n : ℝ) + 1) ^ ε := Real.rpow_le_rpow hn0.le (by linarith) hε
    have hpow0 : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg hn0.le _
    have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    rw [TChi_succ χ n, hcast]
    calc ‖(sumChi χ n - psiChi χ n / ((Real.sqrt n : ℝ) : ℂ))
            + psiChi χ n * (((1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1) : ℝ)) : ℂ)‖
        ≤ ‖sumChi χ n - psiChi χ n / ((Real.sqrt n : ℝ) : ℂ)‖
            + ‖psiChi χ n * (((1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1) : ℝ)) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖ + C * (n : ℝ) ^ ε * Real.log n)
            + C * (n : ℝ) ^ ε * (1 / ((n : ℝ) + 1)) := add_le_add ih hstep
      _ = ‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖
            + C * (n : ℝ) ^ ε * (Real.log n + 1 / ((n : ℝ) + 1)) := by ring
      _ ≤ ‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖
            + C * (n : ℝ) ^ ε * Real.log ((n : ℝ) + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (mul_nonneg hC hpow0))
      _ ≤ ‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖
            + C * ((n : ℝ) + 1) ^ ε * Real.log ((n : ℝ) + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hlog1)

/-- `ψ(n, χ) = O_ε(n^{1/2+ε})` gives `F_χ(n) = O_ε(n^ε)`. -/
theorem twistFBoundEps_of_psiChiBoundEps (χ : DirichletCharacter ℂ N) (hP : PsiChiBoundEps χ) :
    TwistFBoundEps χ := by
  intro ε hε
  obtain ⟨C0, hC0⟩ := hP (ε / 2) (by linarith)
  obtain ⟨C, hC, hPC⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
    ⟨max C0 0, le_max_right _ _, fun n hn => le_trans (hC0 n hn)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  refine ⟨‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖ + C * (2 / ε) + C, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hT := TChi_bound χ hC (by linarith : (0 : ℝ) ≤ ε / 2) hPC n hn
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) = Real.sqrt n * (n : ℝ) ^ (ε / 2) := by
    first
      | rw [Real.rpow_add hn0, Real.sqrt_eq_rpow]
      | rw [Real.rpow_add hn0, ← Real.sqrt_eq_rpow]
  have hdiv : ‖psiChi χ n / ((Real.sqrt n : ℝ) : ℂ)‖ ≤ C * (n : ℝ) ^ (ε / 2) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    first
      | rw [div_le_iff₀ ha]
      | rw [div_le_iff ha]
    calc ‖psiChi χ n‖ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := hPC n hn
      _ = C * (n : ℝ) ^ (ε / 2) * Real.sqrt n := by rw [hpow]; ring
  have hS : ‖sumChi χ n‖ ≤ ‖sumChi χ n - psiChi χ n / ((Real.sqrt n : ℝ) : ℂ)‖
      + ‖psiChi χ n / ((Real.sqrt n : ℝ) : ℂ)‖ := by
    have e : sumChi χ n = (sumChi χ n - psiChi χ n / ((Real.sqrt n : ℝ) : ℂ))
        + psiChi χ n / ((Real.sqrt n : ℝ) : ℂ) := by ring
    have h := norm_add_le (sumChi χ n - psiChi χ n / ((Real.sqrt n : ℝ) : ℂ))
      (psiChi χ n / ((Real.sqrt n : ℝ) : ℂ))
    rw [← e] at h
    exact h
  have hq0 : 0 ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_nonneg hn0.le _
  have hlog : Real.log n ≤ (n : ℝ) ^ (ε / 2) / (ε / 2) := by
    first
      | exact Real.log_le_rpow_div hn0.le (by linarith)
      | (have hy : 0 < (n : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hn0 _
         have hl : Real.log ((n : ℝ) ^ (ε / 2)) = ε / 2 * Real.log n := Real.log_rpow hn0 _
         have h2 := Real.log_le_sub_one_of_pos hy
         rw [hl] at h2
         rw [le_div_iff₀ (by linarith)]
         nlinarith)
  have hsq : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have a3 : C * (n : ℝ) ^ (ε / 2) * Real.log n ≤ C * (2 / ε) * (n : ℝ) ^ ε := by
    have h1 : (n : ℝ) ^ (ε / 2) * Real.log n ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) / (ε / 2)) :=
      mul_le_mul_of_nonneg_left hlog hq0
    have h2 : (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) / (ε / 2)) = 2 / ε * (n : ℝ) ^ ε := by
      rw [← hsq]
      first
        | ring
        | (field_simp; ring)
        | field_simp
    calc C * (n : ℝ) ^ (ε / 2) * Real.log n = C * ((n : ℝ) ^ (ε / 2) * Real.log n) := by ring
      _ ≤ C * ((n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) / (ε / 2))) := mul_le_mul_of_nonneg_left h1 hC
      _ = C * (2 / ε) * (n : ℝ) ^ ε := by rw [h2]; ring
  have hpe : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  have a4 : C * (n : ℝ) ^ (ε / 2) ≤ C * (n : ℝ) ^ ε :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hC
  have a1 : ‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖
      ≤ ‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖ * (n : ℝ) ^ ε :=
    le_mul_of_one_le_right (norm_nonneg _) hpe
  have goal_rhs : (‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖ + C * (2 / ε) + C) * (n : ℝ) ^ ε
      = ‖sumChi χ 1 - psiChi χ 1 / ((Real.sqrt 1 : ℝ) : ℂ)‖ * (n : ℝ) ^ ε
        + C * (2 / ε) * (n : ℝ) ^ ε + C * (n : ℝ) ^ ε := by ring
  rw [goal_rhs]
  linarith

/-- **`ψ(x, χ) = O(x^{1/2+ε})` implies `L(s, χ) ≠ 0` for `Re s > 1/2`**, machine-checked. -/
theorem grhRight_of_psiChiBoundEps (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hP : PsiChiBoundEps χ) :
    GRHRight χ :=
  grhRight_of_twistFBoundEps χ hχ (twistFBoundEps_of_psiChiBoundEps χ hP)

end AST.LEFM.RH
