import AST.RHPartition

/-!
# AST.LEFM — the primes as kernel and tail, as sets (version 9)

`R` is the kernel {2, 3, 5, 7, 11, 13} = the primes up to 13 (`connes_cutoff_primes`).
`tailPrimes` is the set of primes beyond 13. The primes split as the disjoint union of the
two, and the tail is the increasing union of the prime blocks (13, b]. Together with
`euler_tail_block_split`, this is the exact set theory behind ζ = E_R · E_tail.
-/

namespace AST.LEFM.RH

/-- The primes beyond the kernel: `P_{>13} = {p prime | 13 < p}`. -/
def tailPrimes : Set ℕ := {p | p.Prime ∧ 13 < p}

/-- Every prime is in the kernel `R` or in the tail. -/
theorem primes_eq_kernel_union_tail : {p : ℕ | p.Prime} = (↑R : Set ℕ) ∪ tailPrimes := by
  rw [← connes_cutoff_primes]
  ext p
  simp only [tailPrimes, Set.mem_setOf_eq, Set.mem_union, Finset.mem_coe, primesUpTo, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · intro hp
    by_cases h : p ≤ 13
    · exact Or.inl ⟨⟨hp.two_le, h⟩, hp⟩
    · exact Or.inr ⟨hp, by omega⟩
  · rintro (⟨_, hp⟩ | ⟨hp, _⟩) <;> exact hp

/-- The kernel and the tail share no prime. -/
theorem kernel_tail_disjoint : Disjoint (↑R : Set ℕ) tailPrimes := by
  rw [← connes_cutoff_primes, Set.disjoint_left]
  intro p h1 h2
  simp only [Finset.mem_coe, primesUpTo, Finset.mem_filter, Finset.mem_Icc] at h1
  simp only [tailPrimes, Set.mem_setOf_eq] at h2
  obtain ⟨⟨_, h⟩, _⟩ := h1
  obtain ⟨_, h'⟩ := h2
  omega

/-- The tail is the union of the prime blocks `(13, b]`. -/
theorem tailPrimes_eq_iUnion_blocks : tailPrimes = ⋃ b : ℕ, (↑(primeBlock 13 b) : Set ℕ) := by
  ext p
  simp only [tailPrimes, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_coe, primeBlock, Finset.mem_filter,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨p, ⟨h, le_refl p⟩, hp⟩
  · rintro ⟨b, ⟨h, _⟩, hp⟩
    exact ⟨hp, h⟩

/-- The blocks grow with `b`: every prime block `(13, b]` sits inside `(13, b']` for `b ≤ b'`. -/
theorem primeBlock_mono (b b' : ℕ) (hb : b ≤ b') : primeBlock 13 b ⊆ primeBlock 13 b' := by
  intro p hp
  simp only [primeBlock, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  obtain ⟨⟨h1, h2⟩, hp⟩ := hp
  exact ⟨⟨h1, le_trans h2 hb⟩, hp⟩

end AST.LEFM.RH
