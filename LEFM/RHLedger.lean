import AST.RHSets

/-!
# AST.LEFM — the explicit-formula ledger (version 10)

Weil's explicit formula reads as a ledger: a budget (pole and archimedean terms, less the kernel `R`)
is spent by the prime blocks of the tail, and what is left, the margin, equals the sum over the zeros.
These theorems prove the bookkeeping: the margin is the budget less the sum of the block spends for any
finite chain of blocks, it can only fall as blocks are added, and if the zero side is a sum of
nonnegative terms (as it is when every zero is on the line) the blocks never overspend the budget.
They also prove the sign facts the entropy layer uses. They are algebra; they do not assume RH and
do not prove it.
-/

namespace AST.LEFM.RH

/-- The margin left after a finite set of blocks has spent from the budget. -/
def ledgerMargin (budget : ℝ) (spend : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  budget - ∑ b ∈ B, spend b

/-- Disjoint groups of blocks spend independently. -/
theorem ledgerMargin_union (budget : ℝ) (spend : ℕ → ℝ) (A B : Finset ℕ) (h : Disjoint A B) :
    ledgerMargin budget spend (A ∪ B) = ledgerMargin budget spend A - ∑ b ∈ B, spend b := by
  unfold ledgerMargin
  rw [Finset.sum_union h]
  ring

/-- Adding one more block to a chain lowers the margin by exactly that block's spend. -/
theorem ledgerMargin_chain (budget : ℝ) (spend : ℕ → ℝ) (n : ℕ) :
    ledgerMargin budget spend (Finset.range (n + 1))
      = ledgerMargin budget spend (Finset.range n) - spend n := by
  unfold ledgerMargin
  rw [Finset.sum_range_succ]
  ring

/-- With nonnegative spends, the margin can only fall along a chain of blocks. -/
theorem ledgerMargin_antitone (budget : ℝ) (spend : ℕ → ℝ) (hs : ∀ n, 0 ≤ spend n) :
    Antitone (fun n => ledgerMargin budget spend (Finset.range n)) := by
  apply antitone_nat_of_succ_le
  intro n
  show ledgerMargin budget spend (Finset.range (n + 1)) ≤ ledgerMargin budget spend (Finset.range n)
  rw [ledgerMargin_chain]
  linarith [hs n]

/-- Closing the books: if the margin equals a sum of nonnegative zero terms, the blocks never
overspend the budget. -/
theorem spend_le_budget_of_zero_side (budget : ℝ) (spend : ℕ → ℝ) (B Z : Finset ℕ) (h : ℕ → ℝ)
    (hh : ∀ γ ∈ Z, 0 ≤ h γ) (hbook : ledgerMargin budget spend B = ∑ γ ∈ Z, h γ) :
    ∑ b ∈ B, spend b ≤ budget := by
  have h0 : 0 ≤ ∑ γ ∈ Z, h γ := Finset.sum_nonneg hh
  unfold ledgerMargin at hbook
  linarith

/-- Consecutive prime blocks `(a, b]` and `(b, c]` are disjoint. -/
theorem primeBlock_disjoint_consecutive (a b c : ℕ) : Disjoint (primeBlock a b) (primeBlock b c) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [primeBlock, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
  obtain ⟨⟨_, hb⟩, _⟩ := h1
  obtain ⟨⟨hb', _⟩, _⟩ := h2
  omega

/-- The block `(a, c]` is the union of `(a, b]` and `(b, c]`. -/
theorem primeBlock_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    primeBlock a c = primeBlock a b ∪ primeBlock b c := by
  ext p
  simp only [primeBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨ha, hc⟩, hp⟩
    by_cases hb : p ≤ b
    · exact Or.inl ⟨⟨ha, hb⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, hc⟩, hp⟩
  · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨hb, hc⟩, hp⟩)
    · exact ⟨⟨ha, by omega⟩, hp⟩
    · exact ⟨⟨by omega, hc⟩, hp⟩

/-- The tail ledger splits block by block: spending over `(a, c]` is spending over `(a, b]`
and then over `(b, c]`. -/
theorem tail_spend_block_split (spend : ℕ → ℝ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ p ∈ primeBlock a c, spend p = ∑ p ∈ primeBlock a b, spend p + ∑ p ∈ primeBlock b c, spend p := by
  rw [primeBlock_split a b c hab hbc]
  exact Finset.sum_union (primeBlock_disjoint_consecutive a b c)

/-- The Fejér weight `L (sin x / x)²` of a zero on the line is never negative. -/
theorem fejer_weight_nonneg (L x : ℝ) (hL : 0 ≤ L) : 0 ≤ L * (Real.sin x / x) ^ 2 :=
  mul_nonneg hL (sq_nonneg _)

/-- One Shannon term `-p log p` is nonnegative for `0 ≤ p ≤ 1`. -/
theorem shannon_term_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ -(p * Real.log p) := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simp
  · have hl : Real.log p ≤ 0 := by
      first
        | linarith [Real.log_le_sub_one_of_pos h]
        | exact Real.log_nonpos h0 h1
        | exact Real.log_nonpos h1
    have h3 := mul_le_mul_of_nonneg_left hl h.le
    rw [mul_zero] at h3
    linarith

/-- Shannon entropy of weights in `[0, 1]` is nonnegative. -/
theorem shannon_nonneg (S : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ ∑ i ∈ S, -(p i * Real.log (p i)) :=
  Finset.sum_nonneg (fun i hi => shannon_term_nonneg (p i) (hp i hi).1 (hp i hi).2)

/-- A Gram form (the zero side of the matrix ledger, one term per zero) is a sum of squares. -/
theorem gram_form_nonneg (S K : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → ℕ → ℝ) :
    0 ≤ ∑ k ∈ K, (∑ i ∈ S, c i * v i k) ^ 2 :=
  Finset.sum_nonneg (fun k _ => sq_nonneg _)

end AST.LEFM.RH
