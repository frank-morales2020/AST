import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# AST.LEFM — Consequence 3: primality testing (Miller's test)

* `sprp n a`: `n` is a strong probable prime to base `a` (write `n − 1 = 2^s d`, `d` odd: `a^d ≡ 1` or
  `a^{2^r d} ≡ −1 (mod n)` for some `r < s`).
* `sprp_of_prime` (unconditional): every odd prime passes Miller's test to every base it does not divide.
* `millerDet_iff_prime`: under `GRHMillerBound` (Bach 1990: GRH ⟹ every odd composite `n` has a Miller witness
  `a ≤ 2 log² n`), Miller's deterministic test with bases `2 ≤ a ≤ 2 log² n` decides primality.
  `GRH ⟹ GRHMillerBound` is Bach's theorem and is a hypothesis here, not proved.
-/

namespace AST.LEFM.RH

/-- The 2-adic split `n − 1 = 2^s · d`. -/
def mrS (n : ℕ) : ℕ := (n - 1).factorization 2
def mrD (n : ℕ) : ℕ := (n - 1) / 2 ^ mrS n

theorem mr_split (n : ℕ) : 2 ^ mrS n * mrD n = n - 1 :=
  Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2

/-- `n` is a strong probable prime to base `a`. -/
def sprp (n a : ℕ) : Prop :=
  ((a : ZMod n) ^ mrD n = 1) ∨ ∃ r < mrS n, (a : ZMod n) ^ (2 ^ r * mrD n) = -1

instance (n a : ℕ) : Decidable (sprp n a) := by unfold sprp; infer_instance

/-- In a domain, `x^{2^s} = 1` forces `x = 1` or `x^{2^r} = −1` for some `r < s`. -/
theorem mr_chain {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    ∀ s : ℕ, x ^ 2 ^ s = 1 → x = 1 ∨ ∃ r < s, x ^ 2 ^ r = -1 := by
  intro s
  induction s with
  | zero => intro h; left; simpa using h
  | succ s ih =>
    intro h
    have hy : (x ^ 2 ^ s) * (x ^ 2 ^ s) = 1 := by rw [← pow_add, ← two_mul, ← pow_succ']; exact h
    rcases mul_self_eq_one_iff.mp hy with h1 | h1
    · rcases ih h1 with h2 | ⟨r, hr, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨r, by omega, h2⟩
    · exact Or.inr ⟨s, by omega, h1⟩

/-- **Every odd prime passes Miller's test** to every base it does not divide (unconditional). -/
theorem sprp_of_prime {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : ¬ p ∣ a) : sprp p a := by
  have := Fact.mk hp
  have ha0 : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hF : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hx : ((a : ZMod p) ^ mrD p) ^ 2 ^ mrS p = 1 := by
    rw [← pow_mul, mul_comm, mr_split]; exact hF
  rcases mr_chain _ _ hx with h | ⟨r, hr, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨r, hr, ?_⟩
    rw [mul_comm, pow_mul]; exact h

/-- Miller's deterministic test with bases `2 ≤ a ≤ B`, `a < n`. -/
def millerDet (n B : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → a ≤ B → a < n → sprp n a

/-- **Bach's bound** (a theorem under GRH, Bach 1990): every odd composite `n ≥ 3` has a Miller witness
`a ≤ 2 log² n`. A hypothesis here. -/
def GRHMillerBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime →
    ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ 2 * Real.log n ^ 2 ∧ a < n ∧ ¬ sprp n a

/-- **Consequence 3.** Under `GRHMillerBound`, Miller's test with the `⌊2 log² n⌋` smallest bases decides
primality of every odd `n ≥ 3`: a deterministic polynomial-time primality test. -/
theorem millerDet_iff_prime (hB : GRHMillerBound) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    millerDet n ⌊2 * Real.log n ^ 2⌋₊ ↔ n.Prime := by
  constructor
  · intro hM
    by_contra hcomp
    obtain ⟨a, ha2, haB, han, hw⟩ := hB n hn hodd hcomp
    exact hw (hM a ha2 (Nat.le_floor haB) han)
  · intro hp a ha2 _ han
    exact sprp_of_prime hp fun hdvd => by
      have := Nat.le_of_dvd (by omega) hdvd
      omega

/-- The prime direction needs no hypothesis: a prime passes Miller's test for every bound `B`. -/
theorem millerDet_of_prime {n : ℕ} (hp : n.Prime) (B : ℕ) : millerDet n B := by
  intro a ha2 _ han
  exact sprp_of_prime hp fun hdvd => by
    have := Nat.le_of_dvd (by omega) hdvd
    omega

end AST.LEFM.RH
