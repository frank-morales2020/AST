import AST.LEFM

/-!
# Rigorous truncation bounds for the Hardy-Littlewood / Green-Tao constant

`C k = ∏_p beta p k` is the singular series in the Green-Tao asymptotic for
`k`-term arithmetic progressions of primes. This file proves, for every prime
`p ≥ k` (with `n = k - 2`),

    1 - n² / (p - 1)²  ≤  beta p k  ≤  1,

and from that, for all cutoffs `k ≤ N + 1`, `2 ≤ N ≤ M`,

    C(N) · (1 - (k - 2)² / (N - 1))  ≤  C(M)  ≤  C(N),

where `C(N) = ∏_{p ≤ N} beta p k`. Since this holds for every `M`, the infinite
product lies in `[C(N) · (1 - (k-2)²/(N-1)), C(N)]`. Everything is over `ℚ`, by
elementary inequalities (Bernoulli, Weierstrass product, telescoping sum).
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace AST.LEFM.GreenTao

open Finset

/-! ## Positivity (restored from v0.2) -/

theorem arith_pos_of_prime {p k : ℕ} (hp : Nat.Prime p) (_hk : 1 ≤ k) : 0 < arith p k := by
  unfold arith
  split_ifs with hlt
  · have hpPos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
    exact div_pos zero_lt_one hpPos
  · have hge : k ≤ p := Nat.not_lt.mp hlt
    have hpPos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
    have hkLeP : (k : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge
    rw [sub_pos, div_lt_one hpPos]
    linarith

theorem L1_pos_of_prime {p : ℕ} (hp : Nat.Prime p) : 0 < L1 p := by
  unfold L1
  have hpGt1 : (1 : ℚ) < (p : ℚ) := Nat.one_lt_cast.mpr hp.one_lt
  exact div_pos (lt_trans zero_lt_one hpGt1) (sub_pos.mpr hpGt1)

theorem beta_pos_of_prime {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) : 0 < beta p k := by
  rw [beta_eq_arith_mul_L1]
  exact mul_pos (arith_pos_of_prime hp hk) (pow_pos (L1_pos_of_prime hp) (k - 1))

theorem prod_beta_pos {S : Finset ℕ} (hPrime : ∀ p ∈ S, Nat.Prime p) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∏ p ∈ S, beta p k :=
  Finset.prod_pos (fun p hp => beta_pos_of_prime (hPrime p hp) hk)

/-! ## Bernoulli's inequality over `ℚ` (self-contained) -/

theorem bernoulli_rat {a : ℚ} (ha : -1 ≤ a) : ∀ n : ℕ, 1 + (n : ℚ) * a ≤ (1 + a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_rat ha n
    have h1 : 0 ≤ 1 + a := by linarith
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    calc 1 + ((n + 1 : ℕ) : ℚ) * a ≤ (1 + (n : ℚ) * a) * (1 + a) := by
          push_cast
          nlinarith [mul_nonneg hn (sq_nonneg a)]
      _ ≤ (1 + a) ^ n * (1 + a) := mul_le_mul_of_nonneg_right ih h1
      _ = (1 + a) ^ (n + 1) := (pow_succ _ _).symm

/-! ## Local bounds: `1 - (k-2)²/(p-1)² ≤ beta p k ≤ 1` for primes `p ≥ k` -/

theorem beta_le_one {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (hpk : k ≤ p) :
    beta p k ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℚ) < p := by linarith
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpne : (p : ℚ) ≠ 0 := hp0.ne'
  have hpm1ne : (p : ℚ) - 1 ≠ 0 := hpm1.ne'
  have hinv : 1 / (p : ℚ) ≤ 1 := by
    rw [div_le_one hp0]
    linarith
  have hkey : beta p (m + 1) =
      (1 + (m : ℚ) * (-(1 / (p : ℚ)))) * ((p : ℚ) / ((p : ℚ) - 1)) ^ m := by
    have hnlt : ¬ p < m + 1 := by omega
    unfold beta
    rw [if_neg hnlt, Nat.add_sub_cancel]
    push_cast
    ring
  have hB : 1 + (m : ℚ) * (-(1 / (p : ℚ))) ≤ (1 + (-(1 / (p : ℚ)))) ^ m :=
    bernoulli_rat (by linarith) m
  have hone : (1 + (-(1 / (p : ℚ)))) * ((p : ℚ) / ((p : ℚ) - 1)) = 1 := by
    first | (field_simp; ring) | field_simp | ring
  have hq : 0 ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ m :=
    pow_nonneg (div_nonneg hp0.le hpm1.le) m
  rw [hkey]
  calc (1 + (m : ℚ) * (-(1 / (p : ℚ)))) * ((p : ℚ) / ((p : ℚ) - 1)) ^ m
      ≤ (1 + (-(1 / (p : ℚ)))) ^ m * ((p : ℚ) / ((p : ℚ) - 1)) ^ m :=
        mul_le_mul_of_nonneg_right hB hq
    _ = ((1 + (-(1 / (p : ℚ)))) * ((p : ℚ) / ((p : ℚ) - 1))) ^ m := (mul_pow _ _ _).symm
    _ = 1 := by rw [hone, one_pow]

theorem one_sub_sq_le_beta {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k) (hpk : k ≤ p) :
    1 - ((k : ℚ) - 2) ^ 2 / ((p : ℚ) - 1) ^ 2 ≤ beta p k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℚ) < p := by linarith
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpne : (p : ℚ) ≠ 0 := hp0.ne'
  have hpm1ne : (p : ℚ) - 1 ≠ 0 := hpm1.ne'
  have hnp : (n : ℚ) + 2 ≤ (p : ℚ) := by exact_mod_cast hpk
  have hy0 : 0 < 1 / ((p : ℚ) - 1) := div_pos one_pos hpm1
  have hny : (n : ℚ) * (1 / ((p : ℚ) - 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one hpm1]
    linarith
  have he : (p : ℚ) / ((p : ℚ) - 1) = 1 + 1 / ((p : ℚ) - 1) := by
    first | (field_simp; ring) | field_simp | ring
  have hscalar : (1 - (((n + 2 : ℕ) : ℚ) - 1) / (p : ℚ)) * (1 + 1 / ((p : ℚ) - 1)) =
      1 - (n : ℚ) * (1 / ((p : ℚ) - 1)) := by
    push_cast
    first | (field_simp; ring) | field_simp | ring
  have hkey : beta p (n + 2) =
      (1 + 1 / ((p : ℚ) - 1)) ^ n * (1 - (n : ℚ) * (1 / ((p : ℚ) - 1))) := by
    have hnlt : ¬ p < n + 2 := by omega
    unfold beta
    rw [if_neg hnlt, show n + 2 - 1 = n + 1 by omega, he, pow_succ, ← hscalar]
    ring
  have hB : 1 + (n : ℚ) * (1 / ((p : ℚ) - 1)) ≤ (1 + 1 / ((p : ℚ) - 1)) ^ n :=
    bernoulli_rat (by linarith) n
  have hlhs : 1 - (((n + 2 : ℕ) : ℚ) - 2) ^ 2 / ((p : ℚ) - 1) ^ 2 =
      (1 + (n : ℚ) * (1 / ((p : ℚ) - 1))) * (1 - (n : ℚ) * (1 / ((p : ℚ) - 1))) := by
    push_cast
    first | (field_simp; ring) | field_simp | ring
  rw [hkey, hlhs]
  exact mul_le_mul_of_nonneg_right hB (by linarith)

/-! ## Monotone truncations: `C(M) ≤ C(N)` once `k ≤ N + 1` -/

theorem primesUpTo_mono {N M : ℕ} (h : N ≤ M) : primesUpTo N ⊆ primesUpTo M := by
  intro p hp
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, le_trans hp.1.2 h⟩, hp.2⟩

theorem prod_beta_le_one {T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ p ∈ T, Nat.Prime p ∧ k ≤ p) : ∏ p ∈ T, beta p k ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs : ∀ p ∈ s, Nat.Prime p ∧ k ≤ p := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have ihs := ih hs
    have ha' := h a (Finset.mem_insert_self a s)
    have hba : beta a k ≤ 1 := beta_le_one ha'.1 hk ha'.2
    have hP : 0 ≤ ∏ p ∈ s, beta p k := le_of_lt (prod_beta_pos (fun p hp => (hs p hp).1) hk)
    calc beta a k * ∏ p ∈ s, beta p k ≤ 1 * 1 := mul_le_mul hba ihs hP zero_le_one
      _ = 1 := one_mul 1

theorem prod_beta_primesUpTo_antitone {k N M : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N + 1)
    (hNM : N ≤ M) :
    ∏ p ∈ primesUpTo M, beta p k ≤ ∏ p ∈ primesUpTo N, beta p k := by
  have hsub := primesUpTo_mono hNM
  rw [← Finset.prod_sdiff hsub]
  have hT : ∏ p ∈ primesUpTo M \ primesUpTo N, beta p k ≤ 1 := by
    apply prod_beta_le_one hk
    intro p hp
    obtain ⟨hpM, hpN⟩ := Finset.mem_sdiff.mp hp
    have hpPrime := mem_primesUpTo_prime hpM
    refine ⟨hpPrime, ?_⟩
    by_contra hlt
    push_neg at hlt
    apply hpN
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpPrime.two_le, by omega⟩, hpPrime⟩
  have hpos : 0 ≤ ∏ p ∈ primesUpTo N, beta p k :=
    le_of_lt (prod_beta_pos (fun p hp => mem_primesUpTo_prime hp) hk)
  calc (∏ p ∈ primesUpTo M \ primesUpTo N, beta p k) * ∏ p ∈ primesUpTo N, beta p k
      ≤ 1 * ∏ p ∈ primesUpTo N, beta p k := mul_le_mul_of_nonneg_right hT hpos
    _ = ∏ p ∈ primesUpTo N, beta p k := one_mul _

theorem prod_beta_primesUpTo_13 (k : ℕ) :
    ∏ p ∈ primesUpTo 13, beta p k = kernelFactor k := by
  have hEmpty : primesAfter13UpTo 13 = ∅ := by
    unfold primesAfter13UpTo
    first
      | rw [Finset.Icc_eq_empty (by norm_num), Finset.filter_empty]
      | simp
      | decide
  rw [primesUpTo_eq_R_union_after13 le_rfl, hEmpty, Finset.union_empty]
  simp [R, kernelFactor, mul_assoc]

/-- For `k ≤ 14` every truncation past 13 is bounded by the six-prime kernel:
the "R overshoot" is a proven overestimate. -/
theorem truncated_le_kernelFactor {k M : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 14) (hM : 13 ≤ M) :
    ∏ p ∈ primesUpTo M, beta p k ≤ kernelFactor k := by
  rw [← prod_beta_primesUpTo_13]
  exact prod_beta_primesUpTo_antitone hk1 (by omega) hM

/-! ## Lower bound on the tail -/

/-- Weierstrass product inequality, with slack: if `1 - b i ≤ f i` and
`0 ≤ b i ≤ 1`, then `1 - ∑ b ≤ ∏ f`. -/
theorem one_sub_sum_le_prod (T : Finset ℕ) (f b : ℕ → ℚ)
    (h : ∀ i ∈ T, 0 ≤ b i ∧ b i ≤ 1 ∧ 1 - b i ≤ f i) :
    1 - ∑ i ∈ T, b i ≤ ∏ i ∈ T, f i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 ∧ 1 - b i ≤ f i :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ihs := ih hs
    obtain ⟨hb0, hb1, hfa⟩ := h a (Finset.mem_insert_self a s)
    have hP : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => by have := hs i hi; linarith)
    have hS : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg (fun i hi => (hs i hi).1)
    have h1 : (1 - b a) * (1 - ∑ i ∈ s, b i) ≤ (1 - b a) * ∏ i ∈ s, f i :=
      mul_le_mul_of_nonneg_left ihs (by linarith)
    have h2 : (1 - b a) * ∏ i ∈ s, f i ≤ f a * ∏ i ∈ s, f i :=
      mul_le_mul_of_nonneg_right hfa hP
    nlinarith [mul_nonneg hb0 hS]

/-- Telescoping: for a finite set of integers in `(N, B]`,
`∑ 1/(m-1)² ≤ 1/(N-1) - 1/(B-1)`. -/
theorem sum_inv_sq_le {N : ℕ} (hN : 2 ≤ N) (s : Finset ℕ) :
    ∀ B : ℕ, N ≤ B → (∀ m ∈ s, N < m ∧ m ≤ B) →
      ∑ m ∈ s, 1 / ((m : ℚ) - 1) ^ 2 ≤ 1 / ((N : ℚ) - 1) - 1 / ((B : ℚ) - 1) := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro B hB _
    rw [Finset.sum_empty]
    have hNq : (2 : ℚ) ≤ N := by exact_mod_cast hN
    have hBq : (N : ℚ) ≤ B := by exact_mod_cast hB
    have := one_div_le_one_div_of_le (by linarith : (0 : ℚ) < (N : ℚ) - 1)
      (by linarith : (N : ℚ) - 1 ≤ (B : ℚ) - 1)
    linarith
  | @insert a s hlt ih =>
    intro B hB hmem
    have haT := hmem a (Finset.mem_insert_self a s)
    have ha_notin : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha_notin]
    have hNa : N < a := haT.1
    have hs : ∑ m ∈ s, 1 / ((m : ℚ) - 1) ^ 2 ≤
        1 / ((N : ℚ) - 1) - 1 / (((a - 1 : ℕ) : ℚ) - 1) :=
      ih (a - 1) (by omega)
        (fun m hm => ⟨(hmem m (Finset.mem_insert_of_mem hm)).1,
          by have := hlt m hm; omega⟩)
    have hcast : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    rw [hcast] at hs
    have ha3 : (3 : ℚ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
    have hBa : (a : ℚ) ≤ B := by exact_mod_cast haT.2
    have h1 : (0 : ℚ) < (a : ℚ) - 1 - 1 := by linarith
    have h2 : (0 : ℚ) < (a : ℚ) - 1 := by linarith
    have h1ne : (a : ℚ) - 1 - 1 ≠ 0 := h1.ne'
    have h2ne : (a : ℚ) - 1 ≠ 0 := h2.ne'
    have hid : 1 / ((a : ℚ) - 1 - 1) - 1 / ((a : ℚ) - 1) - 1 / ((a : ℚ) - 1) ^ 2 =
        1 / (((a : ℚ) - 1) ^ 2 * ((a : ℚ) - 1 - 1)) := by
      first | (field_simp; ring) | field_simp | ring
    have hpos : 0 < 1 / (((a : ℚ) - 1) ^ 2 * ((a : ℚ) - 1 - 1)) :=
      div_pos one_pos (mul_pos (pow_pos h2 2) h1)
    have hmono : 1 / ((B : ℚ) - 1) ≤ 1 / ((a : ℚ) - 1) :=
      one_div_le_one_div_of_le h2 (by linarith)
    linarith

theorem prod_beta_tail_lower {k N M : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N + 1) (hN : 2 ≤ N)
    (hNM : N ≤ M) :
    (∏ p ∈ primesUpTo N, beta p k) * (1 - ((k : ℚ) - 2) ^ 2 / ((N : ℚ) - 1)) ≤
      ∏ p ∈ primesUpTo M, beta p k := by
  have hsub := primesUpTo_mono hNM
  rw [← Finset.prod_sdiff hsub]
  have hmemT : ∀ p ∈ primesUpTo M \ primesUpTo N, Nat.Prime p ∧ N < p ∧ p ≤ M := by
    intro p hp
    obtain ⟨hpM, hpN⟩ := Finset.mem_sdiff.mp hp
    have hpPrime := mem_primesUpTo_prime hpM
    have hpleM : p ≤ M := by
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hpM
      exact hpM.1.2
    refine ⟨hpPrime, ?_, hpleM⟩
    by_contra hle
    push_neg at hle
    apply hpN
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpPrime.two_le, hle⟩, hpPrime⟩
  have hk2 : (0 : ℚ) ≤ (k : ℚ) - 2 := by
    have : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have hN1 : (0 : ℚ) < (N : ℚ) - 1 := by
    have : (2 : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  have hloc : ∀ p ∈ primesUpTo M \ primesUpTo N,
      0 ≤ ((k : ℚ) - 2) ^ 2 / ((p : ℚ) - 1) ^ 2 ∧
      ((k : ℚ) - 2) ^ 2 / ((p : ℚ) - 1) ^ 2 ≤ 1 ∧
      1 - ((k : ℚ) - 2) ^ 2 / ((p : ℚ) - 1) ^ 2 ≤ beta p k := by
    intro p hp
    obtain ⟨hpPrime, hNp, _⟩ := hmemT p hp
    have hkp : k ≤ p := by omega
    have hkpQ : (k : ℚ) ≤ p := by exact_mod_cast hkp
    have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), ?_, one_sub_sq_le_beta hpPrime hk hkp⟩
    rw [div_le_one (pow_pos hpm1 2)]
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (p : ℚ) - 1 - ((k : ℚ) - 2))
      (by linarith : (0 : ℚ) ≤ (p : ℚ) - 1 + ((k : ℚ) - 2))]
  have hW : 1 - ∑ p ∈ primesUpTo M \ primesUpTo N, ((k : ℚ) - 2) ^ 2 / ((p : ℚ) - 1) ^ 2 ≤
      ∏ p ∈ primesUpTo M \ primesUpTo N, beta p k :=
    one_sub_sum_le_prod _ _ _ hloc
  have hsum : ∑ p ∈ primesUpTo M \ primesUpTo N, ((k : ℚ) - 2) ^ 2 / ((p : ℚ) - 1) ^ 2 ≤
      ((k : ℚ) - 2) ^ 2 / ((N : ℚ) - 1) := by
    have hfac : ∑ p ∈ primesUpTo M \ primesUpTo N, ((k : ℚ) - 2) ^ 2 / ((p : ℚ) - 1) ^ 2 =
        ((k : ℚ) - 2) ^ 2 * ∑ p ∈ primesUpTo M \ primesUpTo N, 1 / ((p : ℚ) - 1) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    have hS := sum_inv_sq_le hN (primesUpTo M \ primesUpTo N) M hNM
      (fun m hm => ⟨(hmemT m hm).2.1, (hmemT m hm).2.2⟩)
    have hM1 : (0 : ℚ) ≤ 1 / ((M : ℚ) - 1) := by
      have : (2 : ℚ) ≤ M := by exact_mod_cast (le_trans hN hNM)
      exact div_nonneg zero_le_one (by linarith)
    have hS' : ∑ p ∈ primesUpTo M \ primesUpTo N, 1 / ((p : ℚ) - 1) ^ 2 ≤
        1 / ((N : ℚ) - 1) := by linarith
    rw [hfac]
    calc ((k : ℚ) - 2) ^ 2 * ∑ p ∈ primesUpTo M \ primesUpTo N, 1 / ((p : ℚ) - 1) ^ 2
        ≤ ((k : ℚ) - 2) ^ 2 * (1 / ((N : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left hS' (sq_nonneg _)
      _ = ((k : ℚ) - 2) ^ 2 / ((N : ℚ) - 1) := mul_one_div _ _
  have hP0 : 0 ≤ ∏ p ∈ primesUpTo N, beta p k :=
    le_of_lt (prod_beta_pos (fun p hp => mem_primesUpTo_prime hp) (by omega))
  have hTlow : 1 - ((k : ℚ) - 2) ^ 2 / ((N : ℚ) - 1) ≤
      ∏ p ∈ primesUpTo M \ primesUpTo N, beta p k := by linarith
  calc (∏ p ∈ primesUpTo N, beta p k) * (1 - ((k : ℚ) - 2) ^ 2 / ((N : ℚ) - 1))
      ≤ (∏ p ∈ primesUpTo N, beta p k) * ∏ p ∈ primesUpTo M \ primesUpTo N, beta p k :=
        mul_le_mul_of_nonneg_left hTlow hP0
    _ = (∏ p ∈ primesUpTo M \ primesUpTo N, beta p k) * ∏ p ∈ primesUpTo N, beta p k :=
        mul_comm _ _

/-- **The enclosure.** For every `M ≥ N`, the truncated singular series `C(M)`
lies in `[C(N) · (1 - (k-2)²/(N-1)), C(N)]`; hence so does its limit. -/
theorem greenTao_truncation_enclosure {k N M : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N + 1)
    (hN : 2 ≤ N) (hNM : N ≤ M) :
    (∏ p ∈ primesUpTo N, beta p k) * (1 - ((k : ℚ) - 2) ^ 2 / ((N : ℚ) - 1)) ≤
        ∏ p ∈ primesUpTo M, beta p k ∧
      ∏ p ∈ primesUpTo M, beta p k ≤ ∏ p ∈ primesUpTo N, beta p k :=
  ⟨prod_beta_tail_lower hk hkN hN hNM, prod_beta_primesUpTo_antitone (by omega) hkN hNM⟩

end AST.LEFM.GreenTao

#print axioms AST.LEFM.GreenTao.arith_pos_of_prime
#print axioms AST.LEFM.GreenTao.L1_pos_of_prime
#print axioms AST.LEFM.GreenTao.beta_pos_of_prime
#print axioms AST.LEFM.GreenTao.prod_beta_pos
#print axioms AST.LEFM.GreenTao.bernoulli_rat
#print axioms AST.LEFM.GreenTao.beta_le_one
#print axioms AST.LEFM.GreenTao.one_sub_sq_le_beta
#print axioms AST.LEFM.GreenTao.primesUpTo_mono
#print axioms AST.LEFM.GreenTao.prod_beta_le_one
#print axioms AST.LEFM.GreenTao.prod_beta_primesUpTo_antitone
#print axioms AST.LEFM.GreenTao.prod_beta_primesUpTo_13
#print axioms AST.LEFM.GreenTao.truncated_le_kernelFactor
#print axioms AST.LEFM.GreenTao.one_sub_sum_le_prod
#print axioms AST.LEFM.GreenTao.sum_inv_sq_le
#print axioms AST.LEFM.GreenTao.prod_beta_tail_lower
#print axioms AST.LEFM.GreenTao.greenTao_truncation_enclosure
