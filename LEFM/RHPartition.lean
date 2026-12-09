import AST.RHCertify

/-!
# AST.LEFM — the tail by prime blocks (version 8)

The window growth of Connes' Weil form adds the primes block by block. These theorems
record the exact algebra of that partition: the finite Euler product splits over
disjoint prime sets, the primes up to `b` split into the primes up to `a` and the block
`(a, b]`, so the Euler product beyond the kernel `R` is a product of prime blocks. The
half-window inequality is the scalar step of the sharper prime-form bound used in 3N.
-/

namespace AST.LEFM.RH

/-- The primes in the block `(a, b]`. -/
def primeBlock (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc a b).filter Nat.Prime

/-- Half-window step: `2ab ≤ a² + b²`, which halves the prime terms with `p^k ≥ √c`. -/
theorem weil_half_window (a b : ℝ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- The finite Euler product splits over disjoint prime sets. -/
theorem E_LEFM_on_union (S T : Finset ℕ) (h : Disjoint S T) (s : ℂ) :
    E_LEFM_on (S ∪ T) s = E_LEFM_on S s * E_LEFM_on T s := by
  first
    | (unfold E_LEFM_on; exact Finset.prod_union h)
    | (simp only [E_LEFM_on]; exact Finset.prod_union h)
    | (rw [E_LEFM_on, E_LEFM_on, E_LEFM_on]; exact Finset.prod_union h)

/-- The primes up to `a` and the block `(a, b]` are disjoint. -/
theorem primesUpTo_primeBlock_disjoint (a b : ℕ) : Disjoint (primesUpTo a) (primeBlock a b) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [primesUpTo, primeBlock, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
  obtain ⟨⟨_, ha⟩, _⟩ := h1
  obtain ⟨⟨hb, _⟩, _⟩ := h2
  omega

/-- The primes up to `b` are the primes up to `a` together with the block `(a, b]`. -/
theorem primesUpTo_block_split (a b : ℕ) (hab : a ≤ b) :
    primesUpTo b = primesUpTo a ∪ primeBlock a b := by
  ext p
  simp only [primesUpTo, primeBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h2, hb⟩, hp⟩
    by_cases ha : p ≤ a
    · exact Or.inl ⟨⟨h2, ha⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
  · rintro (⟨⟨h2, ha⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
    · exact ⟨⟨h2, by omega⟩, hp⟩
    · exact ⟨⟨hp.two_le, hb⟩, hp⟩

/-- Growing the window from `a` to `b` multiplies the Euler product by the block `(a, b]`. -/
theorem E_LEFM_on_block_split (a b : ℕ) (hab : a ≤ b) (s : ℂ) :
    E_LEFM_on (primesUpTo b) s = E_LEFM_on (primesUpTo a) s * E_LEFM_on (primeBlock a b) s := by
  rw [primesUpTo_block_split a b hab]
  exact E_LEFM_on_union _ _ (primesUpTo_primeBlock_disjoint a b) s

/-- Beyond the kernel: the Euler product up to `b ≥ 13` is `E_LEFM` times the block `(13, b]`. -/
theorem euler_tail_block_split (b : ℕ) (hb : 13 ≤ b) (s : ℂ) :
    E_LEFM_on (primesUpTo b) s = E_LEFM s * E_LEFM_on (primeBlock 13 b) s := by
  rw [E_LEFM_on_block_split 13 b hb s, E_LEFM_on_connes_cutoff s]

end AST.LEFM.RH
