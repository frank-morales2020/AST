import AST.RHBlockBoundEps

/-!
# AST.LEFM — the block bound and the size of `F` (version 15)

`F(n) = Σ_{k ≤ n} Λ(k)/√k − 2√n`. Every block deviation is a difference of two values of `F`,
`D(a, b] = F(b) − F(a)`, so the ε-form of the block bound is the same as `F(n) = O_ε(n^ε)`:

  `BlockBoundEps ↔ FBoundEps`.

This turns the converse, RH ⇒ `BlockBoundEps`, into a statement about the single sequence `F(n)`.
-/

namespace AST.LEFM.RH

/-- `F(n) = O_ε(n^ε)` for every `ε > 0`. -/
def FBoundEps : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → |blockF n| ≤ C * (n : ℝ) ^ ε

/-- A block deviation is a difference of two values of `F`. -/
theorem blockDev_eq_F (a b : ℕ) (hab : a ≤ b) :
    blockDev (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) a b = blockF b - blockF a := by
  have h := blockDev_add (fun k => vonM k / Real.sqrt k) (fun t => 2 * Real.sqrt t) 0 a b (Nat.zero_le a) hab
  unfold blockF
  linarith

/-- `F(n) = O_ε(n^ε)` gives the ε-form of the block bound. -/
theorem blockBoundEps_of_FBoundEps (h : FBoundEps) : BlockBoundEps := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨2 * max C 0, ?_⟩
  intro a b ha hab hb2
  rw [blockDev_eq_F a b hab.le]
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
  have h3 : |blockF b - blockF a| ≤ |blockF b| + |blockF a| := by
    have h4 := abs_add_le (blockF b) (-blockF a)
    rw [abs_neg, ← sub_eq_add_neg] at h4
    exact h4
  linarith

/-- The ε-form of the block bound gives `F(n) = O_ε(n^ε)` (through the dyadic chain of V14). -/
theorem FBoundEps_of_blockBoundEps (hB : BlockBoundEps) : FBoundEps := by
  intro ε hε
  obtain ⟨C0, hC0⟩ := hB (ε / 2) (by linarith)
  have hC : BlockBoundPow (max C0 0) (ε / 2) := by
    intro a b ha hab hb2
    exact le_trans (hC0 a b ha hab hb2)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  refine ⟨|blockF 2| + max C0 0 / Real.log 2 * (2 / ε), ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 := blockF_bound_pow (le_max_right C0 0) (by linarith : (0 : ℝ) ≤ ε / 2) hC n hn
  have hlog : Real.log n ≤ (n : ℝ) ^ (ε / 2) / (ε / 2) := by
    first
      | exact Real.log_le_rpow_div hn0.le (by linarith)
      | (have hy : 0 < (n : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hn0 _
         have hl : Real.log ((n : ℝ) ^ (ε / 2)) = ε / 2 * Real.log n := Real.log_rpow hn0 _
         have h2 := Real.log_le_sub_one_of_pos hy
         rw [hl] at h2
         rw [le_div_iff₀ (by linarith)]
         nlinarith)
  have hp0 : 0 ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_nonneg hn0.le _
  have hsq : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have hprod : Real.log n * (n : ℝ) ^ (ε / 2) ≤ 2 / ε * (n : ℝ) ^ ε := by
    have h2 : (n : ℝ) ^ (ε / 2) / (ε / 2) * (n : ℝ) ^ (ε / 2) = 2 / ε * (n : ℝ) ^ ε := by
      rw [← hsq]
      first
        | ring
        | (field_simp; ring)
        | field_simp
    calc Real.log n * (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ (ε / 2) / (ε / 2) * (n : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right hlog hp0
      _ = 2 / ε * (n : ℝ) ^ ε := h2
  have hK1 : 0 ≤ max C0 0 / Real.log 2 :=
    div_nonneg (le_max_right _ _) (Real.log_nonneg (by norm_num))
  have e1 : max C0 0 / Real.log 2 * (Real.log n * (n : ℝ) ^ (ε / 2))
      ≤ max C0 0 / Real.log 2 * (2 / ε * (n : ℝ) ^ ε) :=
    mul_le_mul_of_nonneg_left hprod hK1
  have hpe : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  have e2 : |blockF 2| ≤ |blockF 2| * (n : ℝ) ^ ε := le_mul_of_one_le_right (abs_nonneg _) hpe
  have e3 : max C0 0 / Real.log 2 * (2 / ε * (n : ℝ) ^ ε)
      = max C0 0 / Real.log 2 * (2 / ε) * (n : ℝ) ^ ε := by ring
  rw [add_mul]
  linarith

/-- The two forms are the same statement. -/
theorem blockBoundEps_iff_FBoundEps : BlockBoundEps ↔ FBoundEps :=
  ⟨FBoundEps_of_blockBoundEps, blockBoundEps_of_FBoundEps⟩

/-- `F(n) = O_ε(n^ε)` implies RH. -/
theorem riemannHypothesis_of_FBoundEps (h : FBoundEps) : RiemannHypothesis :=
  riemannHypothesis_of_blockBoundEps (blockBoundEps_of_FBoundEps h)

end AST.LEFM.RH
