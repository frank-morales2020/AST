import AST.RHTail

/-!
# AST.LEFM — sharpness of the kernel bound

`norm_E_LEFM_le_inv_one_sub_eulerAttenuation` bounds `|E_LEFM|` on the critical
line by `(1 - λ(R))⁻¹`. This file proves the bound is attained, at `s = 1/2`.
-/

namespace AST.LEFM.RH

/-- At `s = 1/2` every Euler factor is real. -/
lemma cpow_neg_half_eq_ofReal (p : ℕ) :
    (p : ℂ) ^ (-(1 / 2 : ℂ)) = (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg p)]
  first
    | (push_cast; done)
    | (push_cast; ring_nf; done)
    | (simp; done)
    | (norm_num; done)
    | norm_cast

/-- One factor at `s = 1/2`, written as a real number. -/
lemma one_sub_cpow_neg_half_eq (p : ℕ) :
    (1 : ℂ) - (p : ℂ) ^ (-(1 / 2 : ℂ)) = (((1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) := by
  rw [cpow_neg_half_eq_ofReal p]
  first
    | (push_cast; done)
    | (push_cast; ring)
    | (simp; done)
    | (norm_num; done)

/-- The upper kernel bound is SHARP: `|E_LEFM(1/2)| = (1 - λ(R))⁻¹`. -/
theorem norm_E_LEFM_half_eq :
    ‖E_LEFM (1 / 2 : ℂ)‖ = (1 - eulerAttenuation)⁻¹ := by
  have hsub : 1 - eulerAttenuation = ∏ p ∈ R, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
    unfold eulerAttenuation
    ring
  rw [norm_E_LEFM, hsub, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hb := euler_factor_bounds hp
  rw [one_sub_cpow_neg_half_eq p, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hb.1)]

/-- The point `s = 1/2` lies on the critical line. -/
theorem half_re_eq_half : (1 / 2 : ℂ).re = 1 / 2 := by
  first
    | (norm_num; done)
    | (simp; done)
    | (rw [Complex.div_re]; norm_num)
    | (rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re])

/-- The critical-line bound cannot be improved: some point of the line attains it. -/
theorem kernel_ceiling_attained :
    ∃ s : ℂ, s.re = 1 / 2 ∧ ‖E_LEFM s‖ = (1 - eulerAttenuation)⁻¹ :=
  ⟨1 / 2, half_re_eq_half, norm_E_LEFM_half_eq⟩

end AST.LEFM.RH
