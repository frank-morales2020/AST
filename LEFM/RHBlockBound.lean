import AST.RHLedger

/-!
# AST.LEFM — the block bound (version 11)

`blockDev w m a b` is the deviation of the block `(a, b]`: the weighted sum of `w` over the block minus the
growth `m b - m a` of a main term. With `w n = Λ(n)/√n` and `m t = 2√t` this is the block deviation of the
prime number theorem measured in V10 and V11. The theorems here prove its algebra: deviations add over
consecutive blocks, telescope along any increasing chain, and a uniform per-block bound gives a bound for
every chain. `BlockBound C` states the uniform bound `|D(a, b]| ≤ C log² b` for every block with `b ≤ 2a`.
By von Koch (1901) some `C` works exactly when RH holds; `BlockBoundImpliesRH` records the direction
"block bound ⟹ RH" as a formal target. It is a definition (a statement), not a proved theorem.
-/

namespace AST.LEFM.RH

/-- Deviation of the block `(a, b]`: weighted sum minus the growth of the main term. -/
def blockDev (w : ℕ → ℝ) (m : ℝ → ℝ) (a b : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc a b, w n - (m (b : ℝ) - m (a : ℝ))

/-- An empty block has no deviation. -/
theorem blockDev_self (w : ℕ → ℝ) (m : ℝ → ℝ) (a : ℕ) : blockDev w m a a = 0 := by
  simp [blockDev]

/-- Deviations add over consecutive blocks. -/
theorem blockDev_add (w : ℕ → ℝ) (m : ℝ → ℝ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    blockDev w m a c = blockDev w m a b + blockDev w m b c := by
  have hs : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hb : n ≤ b
      · exact Or.inl ⟨h1, hb⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, h2⟩
  have hd : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    obtain ⟨_, hb⟩ := h1
    obtain ⟨hb', _⟩ := h2
    omega
  unfold blockDev
  rw [hs, Finset.sum_union hd]
  ring

/-- Deviations telescope along any increasing chain of cut points. -/
theorem blockDev_chain (w : ℕ → ℝ) (m : ℝ → ℝ) (x : ℕ → ℕ) (hx : ∀ i, x i ≤ x (i + 1)) (n : ℕ) :
    blockDev w m (x 0) (x n) = ∑ i ∈ Finset.range n, blockDev w m (x i) (x (i + 1)) := by
  have h0 : ∀ k, x 0 ≤ x k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ j hj => exact le_trans hj (hx j)
  induction n with
  | zero => simp [blockDev]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact blockDev_add w m (x 0) (x k) (x (k + 1)) (h0 k) (hx k)

/-- A uniform bound on every block of a chain bounds the whole chain. -/
theorem blockDev_chain_bound (w : ℕ → ℝ) (m : ℝ → ℝ) (x : ℕ → ℕ) (hx : ∀ i, x i ≤ x (i + 1)) (n : ℕ)
    (B : ℝ) (hB : ∀ i, i < n → |blockDev w m (x i) (x (i + 1))| ≤ B) :
    |blockDev w m (x 0) (x n)| ≤ n * B := by
  rw [blockDev_chain w m x hx n]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun i hi => hB i (Finset.mem_range.mp hi))) ?_
  simp

/-- The von Mangoldt weight `Λ(n)`: `log p` if `n` is a power of the prime `p`, else `0`. -/
noncomputable def vonM (n : ℕ) : ℝ := by
  classical
  exact if IsPrimePow n then Real.log (n.minFac : ℝ) else 0

/-- `Λ(n) ≥ 0`. -/
theorem vonM_nonneg (n : ℕ) : 0 ≤ vonM n := by
  unfold vonM
  split_ifs
  · apply Real.log_nonneg
    first
      | exact Nat.one_le_cast.mpr (Nat.minFac_pos n)
      | exact_mod_cast Nat.minFac_pos n
  · exact le_rfl

/-- The block bound with constant `C`: every block `(a, b]` with `2 ≤ a < b ≤ 2a` deviates from the prime
number theorem by at most `C log² b`. -/
def BlockBound (C : ℝ) : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a < b → b ≤ 2 * a →
    |blockDev (fun n => vonM n / Real.sqrt n) (fun t => 2 * Real.sqrt t) a b| ≤ C * Real.log b ^ 2

/-- A larger constant is a weaker bound. -/
theorem BlockBound_mono (C C' : ℝ) (hC : C ≤ C') (h : BlockBound C) : BlockBound C' := by
  intro a b h1 h2 h3
  exact le_trans (h a b h1 h2 h3) (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

/-- The constant that RH gives through Schoenfeld's bound, `1/(4π) + log 2/(16π)`, is positive. -/
theorem rh_block_constant_pos : 0 < 1 / (4 * Real.pi) + Real.log 2 / (16 * Real.pi) := by
  have hpi := Real.pi_pos
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  apply add_pos
  · exact div_pos one_pos (by linarith)
  · exact div_pos hl (by linarith)

/-- The formal target (a statement, not a theorem): a uniform block bound implies RH. -/
def BlockBoundImpliesRH : Prop :=
  (∃ C : ℝ, BlockBound C) → RiemannHypothesis

end AST.LEFM.RH
