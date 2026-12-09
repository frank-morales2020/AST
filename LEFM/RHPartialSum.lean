import AST.RHConverse

/-!
# AST.LEFM — from the prime counting error to the block bound (version 15)

`ψ(n) = Σ_{k ≤ n} Λ(k)`. If `ψ(n) − n = O_ε(n^{1/2+ε})` for every `ε > 0` (`PsiBoundEps`), then
`F(n) = O_ε(n^ε)`, hence the ε-form of the block bound, hence RH. The proof is summation by parts, done by
induction: with `E(n) = ψ(n) − n` and `T(n) = S(n) − E(n)/√n`, where `S(n) = Σ_{k ≤ n} (Λ(k) − 1)/√k`,

  `T(n + 1) = T(n) + E(n) (1/√n − 1/√(n+1))`,   `0 ≤ 1/√n − 1/√(n+1) ≤ 1/(√n (n+1))`,

and `log n + 1/(n+1) ≤ log (n+1)` closes the induction `|T(n)| ≤ |T(1)| + C n^ε log n`.
Classically `PsiBoundEps` is equivalent to RH; this file proves the direction `PsiBoundEps ⇒ RH`.
-/

namespace AST.LEFM.RH

/-- Chebyshev's `ψ(n) = Σ_{k ≤ n} Λ(k)`. -/
noncomputable def psiN (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, vonM k

/-- `ψ(n) − n = O_ε(n^{1/2+ε})` for every `ε > 0`. -/
def PsiBoundEps : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |psiN n - (n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-- `S(n) = Σ_{k ≤ n} (Λ(k) − 1)/√k`. -/
noncomputable def sumS (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (vonM k - 1) / Real.sqrt k

/-- `1/a − 1/b ≤ 1/(a b²)` when `b² = a² + 1`. -/
theorem inv_step_aux {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : b ^ 2 = a ^ 2 + 1) :
    1 / a - 1 / b ≤ 1 / (a * b ^ 2) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have key : (1 * b - a * 1) * (a * b ^ 2) - 1 * (a * b) = -(a ^ 2 * b * (b - a)) := by
    linear_combination (a * b) * h
  have hnn : 0 ≤ a ^ 2 * b * (b - a) :=
    mul_nonneg (mul_nonneg (sq_nonneg a) hb.le) (sub_nonneg.mpr hab)
  rw [div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hb)]
  first
    | (rw [div_le_div_iff₀ (mul_pos ha hb) (mul_pos ha (pow_pos hb 2))]; nlinarith [key, hnn])
    | (rw [div_le_div_iff (mul_pos ha hb) (mul_pos ha (pow_pos hb 2))]; nlinarith [key, hnn])

/-- `F(n) = S(n) − (2√n − Σ_{k ≤ n} 1/√k)`. -/
theorem blockF_eq_sumS (n : ℕ) : blockF n = sumS n - sqrtGap n := by
  have hI : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    constructor <;> intro h <;> omega
  unfold blockF blockDev sqrtGap sumS
  rw [hI]
  simp only [sub_div, Finset.sum_sub_distrib, Nat.cast_zero, Real.sqrt_zero, mul_zero, sub_zero]
  ring

theorem sumS_succ (n : ℕ) :
    sumS (n + 1) = sumS n + (vonM (n + 1) - 1) / Real.sqrt ((n : ℝ) + 1) := by
  unfold sumS
  rw [Finset.sum_Icc_succ_top (by omega)]
  first
    | (push_cast; ring)
    | push_cast
    | simp only [Nat.cast_succ]
    | simp [Nat.cast_add]

theorem psiN_succ (n : ℕ) : psiN (n + 1) = psiN n + vonM (n + 1) := by
  unfold psiN
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- One step of summation by parts. -/
theorem T_succ (n : ℕ) :
    sumS (n + 1) - (psiN (n + 1) - ((n + 1 : ℕ) : ℝ)) / Real.sqrt ((n + 1 : ℕ) : ℝ)
      = (sumS n - (psiN n - n) / Real.sqrt n)
        + (psiN n - n) * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1)) := by
  rw [sumS_succ, psiN_succ]
  first
    | (push_cast; ring)
    | (simp only [Nat.cast_succ]; ring)
    | (simp only [Nat.cast_add, Nat.cast_one]; ring)

/-- `log n + 1/(n+1) ≤ log (n+1)`. -/
theorem log_succ_ge (n : ℕ) (hn : 1 ≤ n) : Real.log n + 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
  rw [Real.log_div (ne_of_gt hn0) (ne_of_gt hn1)] at h
  have e : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
    first
      | (field_simp; ring)
      | field_simp
      | (rw [div_sub_one (ne_of_gt hn1)]; ring)
  linarith

/-- One summation-by-parts term: `|E (1/√n − 1/√(n+1))| ≤ C n^ε/(n+1)` when `|E| ≤ C n^{1/2+ε}`. -/
theorem step_term_le {C ε : ℝ} (hC : 0 ≤ C) (n : ℕ) (hn : 1 ≤ n) {E : ℝ}
    (hE : |E| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    |E * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))| ≤ C * (n : ℝ) ^ ε * (1 / ((n : ℝ) + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hab : Real.sqrt n ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hb2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = Real.sqrt n ^ 2 + 1 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hstep := inv_step_aux ha hab hb2
  have hb2' : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  rw [hb2'] at hstep
  have hnn : 0 ≤ 1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le ha hab
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 2 + ε) = Real.sqrt n * (n : ℝ) ^ ε := by
    first
      | rw [Real.rpow_add hn0, Real.sqrt_eq_rpow]
      | rw [Real.rpow_add hn0, ← Real.sqrt_eq_rpow]
  have hC0 : 0 ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := mul_nonneg hC (Real.rpow_nonneg hn0.le _)
  have hq : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have hcancel : Real.sqrt n * (1 / (Real.sqrt n * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by
    have hane : Real.sqrt n ≠ 0 := ne_of_gt ha
    first
      | (field_simp; ring)
      | field_simp
      | (rw [mul_one_div, ← div_div, div_self hane])
  rw [abs_mul, abs_of_nonneg hnn]
  calc |E| * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))
      ≤ (C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) * (1 / (Real.sqrt n * ((n : ℝ) + 1))) :=
        mul_le_mul hE hstep hnn hC0
    _ = C * (n : ℝ) ^ ε * (Real.sqrt n * (1 / (Real.sqrt n * ((n : ℝ) + 1)))) := by
        rw [hpow]
        ring
    _ = C * (n : ℝ) ^ ε * (1 / ((n : ℝ) + 1)) := by rw [hcancel]

/-- Summation by parts, as an induction: `|T(n)| ≤ |T(1)| + C n^ε log n`. -/
theorem T_bound {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hP : ∀ n : ℕ, 1 ≤ n → |psiN n - (n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) (n : ℕ) (hn : 1 ≤ n) :
    |sumS n - (psiN n - n) / Real.sqrt n|
      ≤ |sumS 1 - (psiN 1 - 1) / Real.sqrt 1| + C * (n : ℝ) ^ ε * Real.log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    first
      | simp
      | norm_num
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hstep := step_term_le hC n hn (hP n hn)
    have hlog := log_succ_ge n hn
    have hpow : (n : ℝ) ^ ε ≤ ((n : ℝ) + 1) ^ ε := Real.rpow_le_rpow hn0.le (by linarith) hε
    have hpow0 : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg hn0.le _
    have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    rw [T_succ n, hcast]
    calc |(sumS n - (psiN n - n) / Real.sqrt n)
            + (psiN n - n) * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))|
        ≤ |sumS n - (psiN n - n) / Real.sqrt n|
            + |(psiN n - n) * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))| := abs_add_le _ _
      _ ≤ (|sumS 1 - (psiN 1 - 1) / Real.sqrt 1| + C * (n : ℝ) ^ ε * Real.log n)
            + C * (n : ℝ) ^ ε * (1 / ((n : ℝ) + 1)) := add_le_add ih hstep
      _ = |sumS 1 - (psiN 1 - 1) / Real.sqrt 1|
            + C * (n : ℝ) ^ ε * (Real.log n + 1 / ((n : ℝ) + 1)) := by ring
      _ ≤ |sumS 1 - (psiN 1 - 1) / Real.sqrt 1| + C * (n : ℝ) ^ ε * Real.log ((n : ℝ) + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (mul_nonneg hC hpow0))
      _ ≤ |sumS 1 - (psiN 1 - 1) / Real.sqrt 1| + C * ((n : ℝ) + 1) ^ ε * Real.log ((n : ℝ) + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hlog1)

/-- `ψ(n) − n = O_ε(n^{1/2+ε})` gives `F(n) = O_ε(n^ε)`. -/
theorem FBoundEps_of_psiBoundEps (hP : PsiBoundEps) : FBoundEps := by
  intro ε hε
  obtain ⟨C0, hC0⟩ := hP (ε / 2) (by linarith)
  obtain ⟨C, hC, hPC⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → |psiN n - (n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
    ⟨max C0 0, le_max_right _ _, fun n hn => le_trans (hC0 n hn)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  refine ⟨|sumS 1 - (psiN 1 - 1) / Real.sqrt 1| + 2 + C * (2 / ε) + C, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have ha : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hT := T_bound hC (by linarith : (0 : ℝ) ≤ ε / 2) hPC n (by omega)
  have hG := sqrtGap_abs_le n
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) = Real.sqrt n * (n : ℝ) ^ (ε / 2) := by
    first
      | rw [Real.rpow_add hn0, Real.sqrt_eq_rpow]
      | rw [Real.rpow_add hn0, ← Real.sqrt_eq_rpow]
  have hdiv : |(psiN n - n) / Real.sqrt n| ≤ C * (n : ℝ) ^ (ε / 2) := by
    rw [abs_div, abs_of_pos ha]
    first
      | rw [div_le_iff₀ ha]
      | rw [div_le_iff ha]
    calc |psiN n - (n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := hPC n (by omega)
      _ = C * (n : ℝ) ^ (ε / 2) * Real.sqrt n := by rw [hpow]; ring
  have hS : |blockF n| ≤ |sumS n - (psiN n - n) / Real.sqrt n| + |(psiN n - n) / Real.sqrt n| + 2 := by
    rw [blockF_eq_sumS n]
    have e : sumS n - sqrtGap n
        = ((sumS n - (psiN n - n) / Real.sqrt n) + (psiN n - n) / Real.sqrt n) + (-sqrtGap n) := by ring
    rw [e]
    have h1 := abs_add_le ((sumS n - (psiN n - n) / Real.sqrt n) + (psiN n - n) / Real.sqrt n) (-sqrtGap n)
    have h2 := abs_add_le (sumS n - (psiN n - n) / Real.sqrt n) ((psiN n - n) / Real.sqrt n)
    rw [abs_neg] at h1
    linarith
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
  have a1 : |sumS 1 - (psiN 1 - 1) / Real.sqrt 1| ≤ |sumS 1 - (psiN 1 - 1) / Real.sqrt 1| * (n : ℝ) ^ ε :=
    le_mul_of_one_le_right (abs_nonneg _) hpe
  have a2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ ε := by linarith
  have goal_rhs : (|sumS 1 - (psiN 1 - 1) / Real.sqrt 1| + 2 + C * (2 / ε) + C) * (n : ℝ) ^ ε
      = |sumS 1 - (psiN 1 - 1) / Real.sqrt 1| * (n : ℝ) ^ ε + 2 * (n : ℝ) ^ ε
        + C * (2 / ε) * (n : ℝ) ^ ε + C * (n : ℝ) ^ ε := by ring
  rw [goal_rhs]
  linarith

/-- `ψ(n) − n = O_ε(n^{1/2+ε})` gives the ε-form of the block bound. -/
theorem blockBoundEps_of_psiBoundEps (hP : PsiBoundEps) : BlockBoundEps :=
  blockBoundEps_of_FBoundEps (FBoundEps_of_psiBoundEps hP)

/-- **`ψ(x) = x + O(x^{1/2+ε})` implies RH**, machine-checked. -/
theorem riemannHypothesis_of_psiBoundEps (hP : PsiBoundEps) : RiemannHypothesis :=
  riemannHypothesis_of_blockBoundEps (blockBoundEps_of_psiBoundEps hP)

end AST.LEFM.RH
