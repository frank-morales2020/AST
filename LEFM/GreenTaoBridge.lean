import AST.LEFM

/-!
# The bridge: `L1Factor` IS `E_LEFM_on R 1`

`AST.LEFM.GreenTao.L1Factor` was introduced as the product of `p/(p-1)` over the
anchor kernel. This file identifies it with the library's own finite Euler
product evaluated at `s = 1`, which is what makes the factorization of the
Green-Tao singular series a statement about `E_LEFM_on` rather than about an
unrelated rational number.
-/

namespace AST.LEFM.GreenTao

open Complex Finset

/-- `z ^ (-1 : C) = z` inverted. -/
theorem cpow_neg_one_eq_inv (z : Complex) : z ^ (-(1 : Complex)) = z⁻¹ := by
  first
    | exact Complex.cpow_neg_one z
    | rw [Complex.cpow_neg, Complex.cpow_one]
    | simp [Complex.cpow_neg, Complex.cpow_one]

/-- The finite Euler product over the anchor kernel at `s = 1`. -/
theorem E_LEFM_on_R_at_one : E_LEFM_on R 1 = 1001 / 192 := by
  unfold E_LEFM_on
  norm_num [R, cpow_neg_one_eq_inv]

/-- `L1Factor` is exactly `E_LEFM_on R 1`. -/
theorem L1Factor_eq_E_LEFM_on_R_at_one :
    ((L1Factor : Rat) : Complex) = E_LEFM_on R 1 := by
  rw [E_LEFM_on_R_at_one, L1Factor_eq]
  norm_num

/-- The kernel's share of the Green-Tao singular series, as a power of the
library's own Euler product. -/
theorem kernelFactor_eq_arith_mul_E_LEFM (k : Nat) :
    ((kernelFactor k : Rat) : Complex)
      = ((arithFactor k : Rat) : Complex) * E_LEFM_on R 1 ^ (k - 1) := by
  rw [kernelFactor_factorization, ← L1Factor_eq_E_LEFM_on_R_at_one]
  push_cast
  ring

end AST.LEFM.GreenTao

#print axioms AST.LEFM.GreenTao.cpow_neg_one_eq_inv
#print axioms AST.LEFM.GreenTao.E_LEFM_on_R_at_one
#print axioms AST.LEFM.GreenTao.L1Factor_eq_E_LEFM_on_R_at_one
#print axioms AST.LEFM.GreenTao.kernelFactor_eq_arith_mul_E_LEFM
