import AST.PrimeGapsRH

/-!
# AST.LEFM — Consequence 7: cryptography

* `rh_nextPrime_le`: under RH, incremental prime search (key generation by "next prime after `n`") stops within
  `K n^{1/2+ε}` steps.
* `xorCipher_dec_enc`: the keystream cipher of the notebook decrypts correctly (`dec ∘ enc = id`).
No security claim is proved.
-/

namespace AST.LEFM.RH

/-- The least prime `> n`. -/
noncomputable def nextPrime (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (n + 1))

theorem nextPrime_spec (n : ℕ) : n < nextPrime n ∧ (nextPrime n).Prime := by
  have h := Nat.find_spec (Nat.exists_infinite_primes (n + 1))
  exact ⟨by unfold nextPrime; omega, h.2⟩

theorem nextPrime_le {n p : ℕ} (hp : p.Prime) (hnp : n < p) : nextPrime n ≤ p :=
  Nat.find_min' _ ⟨hnp, hp⟩

/-- **Consequence 7 (RH ⟹ fast prime generation).** Under RH, the next prime after `n ≥ 1` is at most
`n + K n^{1/2+ε}`. -/
theorem rh_nextPrime_le (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → (nextPrime n : ℝ) ≤ n + K * (n : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨K, hK⟩ := rh_prime_gap hRH ε hε
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := hK n (by exact_mod_cast hn)
  have : nextPrime n ≤ p := nextPrime_le hp (by exact_mod_cast h1)
  calc (nextPrime n : ℝ) ≤ p := by exact_mod_cast this
    _ ≤ _ := h2

/-- The keystream cipher: byte `i` is XORed with `ks i`. -/
def xorCipher (ks : ℕ → ℕ) (m : List ℕ) : List ℕ := m.mapIdx fun i b => b ^^^ ks i

/-- Decryption is encryption with the same keystream: `dec ∘ enc = id`. -/
theorem xorCipher_dec_enc (ks : ℕ → ℕ) (m : List ℕ) : xorCipher ks (xorCipher ks m) = m := by
  unfold xorCipher
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [Nat.xor_assoc]

end AST.LEFM.RH
