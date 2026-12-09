import AST.GRHAll

/-!
# AST.LEFM — GRH for every character from its own bound, in ψ form and block form (version 19)

V18 proved GRH for every Dirichlet character `χ ≠ 1` from the bound for the primitive character `χ*` inducing it.
This file removes `χ*` from the hypothesis and adds the block form.

* **Transfer.** `χ(k) = χ*(k)` when `gcd(k, N) = 1`, and `χ(k) = 0` otherwise; a prime power `p^a ≤ n` with
  `p ∣ N` divides `N^{⌊log₂ n⌋}`. Hence `‖ψ(n, χ*) − ψ(n, χ)‖ ≤ Σ_{d ∣ N^{⌊log₂ n⌋}} Λ(d) = ⌊log₂ n⌋ log N`
  (`psiChi_primitive_sub`), and the bound for `χ` gives the bound for `χ*` (`psiChiBoundEps_primitive`).
* **Block form.** A twisted block bound on `1 ≤ a < b ≤ 2a` gives `F_χ(n) = O(n^ε)` along the dyadic chain
  (`twist_dyadic`, `twistFBoundEps_of_twistBlockBoundEps`); with V16 the two forms are equivalent.

Results: `grhChi_of_psiChiBoundEps_any` (every `χ ≠ 1`, hypothesis on `χ` itself) and
`grhChi_of_twistBlockBoundEps_any` (every `χ ≠ 1`, block form).
-/

namespace AST.LEFM.RH

variable {N : ℕ} [NeZero N]

/-- A prime power `k ≤ n` sharing a factor with `N` divides `N^{⌊log₂ n⌋}`. -/
theorem dvd_pow_log_of_not_coprime {M k n : ℕ} (hkn : k ≤ n)
    (hΛ : (ArithmeticFunction.vonMangoldt k : ℝ) ≠ 0) (hc : ¬ k.Coprime M) : k ∣ M ^ Nat.log 2 n := by
  have hpp : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
  obtain ⟨p, a, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  have hpM : p ∣ M := by
    by_contra h
    exact hc (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr h))
  have hal : a ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_le_pow_left hp.two_le a) hkn)
  exact (pow_dvd_pow_of_dvd hpM a).trans (pow_dvd_pow M hal)

/-- Term by term: `χ*` and `χ` differ only at `k` not coprime to `N`. -/
theorem chiLam_primitive_sub_le (χ : DirichletCharacter ℂ N) (n k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
    ‖chiLam χ.primitiveCharacter k - chiLam χ k‖
      ≤ if k ∣ N ^ Nat.log 2 n then ArithmeticFunction.vonMangoldt k else 0 := by
  rw [Finset.mem_Icc] at hk
  have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
  have hnn : 0 ≤ (if k ∣ N ^ Nat.log 2 n then ArithmeticFunction.vonMangoldt k else 0) := by
    split_ifs
    · exact hΛ0
    · exact le_rfl
  by_cases hc : k.Coprime N
  · have hχ : χ.primitiveCharacter (k : ZMod χ.conductor) = χ (k : ZMod N) := by
      have h := χ.primitiveCharacter_apply_of_isCoprime (a := (k : ℤ)) (Nat.isCoprime_iff_coprime.mpr hc)
      simpa using h
    have e : chiLam χ.primitiveCharacter k - chiLam χ k = 0 := by
      simp only [chiLam, hχ, sub_self]
    rw [e, norm_zero]
    exact hnn
  · have hχ0 : χ (k : ZMod N) = 0 := by
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]
      exact hc
    have e : chiLam χ.primitiveCharacter k - chiLam χ k
        = χ.primitiveCharacter (k : ZMod χ.conductor) * ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) := by
      simp only [chiLam, hχ0, zero_mul, sub_zero]
    rw [e]
    have hle : ‖χ.primitiveCharacter (k : ZMod χ.conductor) * ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖
        ≤ ArithmeticFunction.vonMangoldt k := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
      exact mul_le_of_le_one_left hΛ0 (DirichletCharacter.norm_le_one _ _)
    by_cases hΛ : ArithmeticFunction.vonMangoldt k = 0
    · have h0 : ‖χ.primitiveCharacter (k : ZMod χ.conductor) * ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖
          = 0 := by
        rw [hΛ]
        simp
      rw [h0]
      exact hnn
    · rw [if_pos (dvd_pow_log_of_not_coprime hk.2 hΛ hc)]
      exact hle

/-- `‖ψ(n, χ*) − ψ(n, χ)‖ ≤ ⌊log₂ n⌋ · log N`. -/
theorem psiChi_primitive_sub (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖psiChi χ.primitiveCharacter n - psiChi χ n‖ ≤ (Nat.log 2 n : ℝ) * Real.log N := by
  have hM0 : N ^ Nat.log 2 n ≠ 0 := pow_ne_zero _ (NeZero.ne N)
  have hsub : psiChi χ.primitiveCharacter n - psiChi χ n
      = ∑ k ∈ Finset.Icc 1 n, (chiLam χ.primitiveCharacter k - chiLam χ k) := by
    simp only [psiChi, Finset.sum_sub_distrib]
  rw [hsub]
  calc ‖∑ k ∈ Finset.Icc 1 n, (chiLam χ.primitiveCharacter k - chiLam χ k)‖
      ≤ ∑ k ∈ Finset.Icc 1 n, ‖chiLam χ.primitiveCharacter k - chiLam χ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n,
          (if k ∣ N ^ Nat.log 2 n then ArithmeticFunction.vonMangoldt k else 0) :=
        Finset.sum_le_sum (fun k hk => chiLam_primitive_sub_le χ n k hk)
    _ = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ∣ N ^ Nat.log 2 n), ArithmeticFunction.vonMangoldt k :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ k ∈ (N ^ Nat.log 2 n).divisors, ArithmeticFunction.vonMangoldt k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_filter] at hk
          exact Nat.mem_divisors.mpr ⟨hk.2, hM0⟩
        · intro k _ _
          exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ((N ^ Nat.log 2 n : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 n : ℝ) * Real.log N := by
        rw [Nat.cast_pow, Real.log_pow]

/-- **Transfer**: the bound for `χ` gives the bound for the primitive `χ*`. -/
theorem psiChiBoundEps_primitive (χ : DirichletCharacter ℂ N) (h : PsiChiBoundEps χ) :
    PsiChiBoundEps χ.primitiveCharacter := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C + 2 / Real.log 2 * Real.log N, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hk : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have h := Real.natLog_le_logb n 2
    simpa [Real.logb] using h
  have hkl : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := (le_div_iff₀ hl2).mp hk
  have hlog : Real.log n ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
    Real.log_le_rpow_div hn0 (by norm_num)
  have e2 : (n : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
  have hhalf : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hL : (Nat.log 2 n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    linarith
  have hLN : (Nat.log 2 n : ℝ) * Real.log N ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) / Real.log 2 * Real.log N :=
    mul_le_mul_of_nonneg_right hL hlN
  have e3 : 2 * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) / Real.log 2 * Real.log N
      = 2 / Real.log 2 * Real.log N * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by ring
  have hsub := psiChi_primitive_sub χ n
  have htri : ‖psiChi χ.primitiveCharacter n‖
      ≤ ‖psiChi χ.primitiveCharacter n - psiChi χ n‖ + ‖psiChi χ n‖ := by
    have h := norm_add_le (psiChi χ.primitiveCharacter n - psiChi χ n) (psiChi χ n)
    rwa [sub_add_cancel] at h
  have hψ := hC n hn
  have e4 : (C + 2 / Real.log 2 * Real.log N) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)
      = C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) + 2 / Real.log 2 * Real.log N * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by ring
  linarith

/-- **GRH for every Dirichlet character `χ ≠ 1` from its own bound**: if `ψ(x, χ) = O(x^{1/2+ε})` for every
`ε > 0`, every zero of `L(s, χ)` with `Re s > 0` has `Re s = 1/2`. -/
theorem grhChi_of_psiChiBoundEps_any (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hψ : PsiChiBoundEps χ) :
    GRHChi χ :=
  grhChi_all_of_psiChiBoundEps χ hχ (psiChiBoundEps_primitive χ hψ)

/-- The dyadic chain for the twisted sums: `‖F_χ(n)‖ ≤ ‖F_χ(1)‖ + j · C n^ε` for `1 ≤ n ≤ 2^j`. -/
theorem twist_dyadic (χ : DirichletCharacter ℂ N) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hB : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 2 * a → ‖sumChi χ b - sumChi χ a‖ ≤ C * (b : ℝ) ^ ε) :
    ∀ j n : ℕ, 1 ≤ n → n ≤ 2 ^ j → ‖sumChi χ n‖ ≤ ‖sumChi χ 1‖ + (j : ℝ) * (C * (n : ℝ) ^ ε) := by
  intro j
  induction j with
  | zero =>
    intro n hn1 hn2
    have h1 : n = 1 := by
      rw [pow_zero] at hn2
      omega
    subst h1
    simp
  | succ j ih =>
    intro n hn1 hn2
    have hpos : 0 ≤ C * (n : ℝ) ^ ε := mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have ecast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := Nat.cast_succ j
    rw [ecast]
    by_cases hle : n ≤ 2 ^ j
    · have h := ih n hn1 hle
      have e : ((j : ℝ) + 1) * (C * (n : ℝ) ^ ε) = (j : ℝ) * (C * (n : ℝ) ^ ε) + C * (n : ℝ) ^ ε := by ring
      linarith
    · push_neg at hle
      have ha1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hb2 : n ≤ 2 * 2 ^ j := by
        have h := hn2
        rw [pow_succ] at h
        first
          | omega
          | linarith
      have hblk := hB (2 ^ j) n ha1 hle hb2
      have hIH := ih (2 ^ j) ha1 le_rfl
      have hmono : (((2 ^ j : ℕ) : ℝ)) ^ ε ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle.le) hε
      have hj : (j : ℝ) * (C * (((2 ^ j : ℕ) : ℝ)) ^ ε) ≤ (j : ℝ) * (C * (n : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hC) (Nat.cast_nonneg _)
      have htri : ‖sumChi χ n‖ ≤ ‖sumChi χ n - sumChi χ (2 ^ j)‖ + ‖sumChi χ (2 ^ j)‖ := by
        have h := norm_add_le (sumChi χ n - sumChi χ (2 ^ j)) (sumChi χ (2 ^ j))
        rwa [sub_add_cancel] at h
      have e : ((j : ℝ) + 1) * (C * (n : ℝ) ^ ε) = (j : ℝ) * (C * (n : ℝ) ^ ε) + C * (n : ℝ) ^ ε := by ring
      linarith

/-- **Block form**: the twisted block bound gives `F_χ(n) = O(n^ε)` for every `ε > 0`. -/
theorem twistFBoundEps_of_twistBlockBoundEps (χ : DirichletCharacter ℂ N) (hB : TwistBlockBoundEps χ) :
    TwistFBoundEps χ := by
  intro ε hε
  obtain ⟨C0, hC0⟩ := hB (ε / 2) (by linarith)
  have hC : 0 ≤ max C0 0 := le_max_right _ _
  have hB' : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 2 * a →
      ‖sumChi χ b - sumChi χ a‖ ≤ max C0 0 * (b : ℝ) ^ (ε / 2) := fun a b ha hab hb2 =>
    le_trans (hC0 a b ha hab hb2)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  refine ⟨‖sumChi χ 1‖ + max C0 0 * (2 / ε / Real.log 2 + 1), fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD := twist_dyadic χ hC (by linarith : (0 : ℝ) ≤ ε / 2) hB' (Nat.log 2 n + 1) n hn
    (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have ecast : ((Nat.log 2 n + 1 : ℕ) : ℝ) = (Nat.log 2 n : ℝ) + 1 := Nat.cast_succ _
  rw [ecast] at hD
  have hk : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have h := Real.natLog_le_logb n 2
    simpa [Real.logb] using h
  have hkl : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := (le_div_iff₀ hl2).mp hk
  have hlog : Real.log n ≤ (n : ℝ) ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hn0.le (by linarith)
  have e1 : (n : ℝ) ^ (ε / 2) / (ε / 2) = 2 / ε * (n : ℝ) ^ (ε / 2) := by ring
  have hx0 : 0 ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_nonneg hn0.le _
  have hxy : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have hxle : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hy1 : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ 2 / ε * (n : ℝ) ^ (ε / 2) := by linarith
  have h2 : (Nat.log 2 n : ℝ) * (n : ℝ) ^ (ε / 2) * Real.log 2 ≤ 2 / ε * (n : ℝ) ^ ε := by
    calc (Nat.log 2 n : ℝ) * (n : ℝ) ^ (ε / 2) * Real.log 2
        = ((Nat.log 2 n : ℝ) * Real.log 2) * (n : ℝ) ^ (ε / 2) := by ring
      _ ≤ (2 / ε * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_right h1 hx0
      _ = 2 / ε * (n : ℝ) ^ ε := by rw [mul_assoc, hxy]
  have h3 : (Nat.log 2 n : ℝ) * (n : ℝ) ^ (ε / 2) ≤ 2 / ε * (n : ℝ) ^ ε / Real.log 2 :=
    (le_div_iff₀ hl2).mpr h2
  have e3 : 2 / ε * (n : ℝ) ^ ε / Real.log 2 = 2 / ε / Real.log 2 * (n : ℝ) ^ ε := by ring
  have f1 : max C0 0 * ((Nat.log 2 n : ℝ) * (n : ℝ) ^ (ε / 2)) ≤ max C0 0 * (2 / ε / Real.log 2 * (n : ℝ) ^ ε) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have f2 : max C0 0 * (n : ℝ) ^ (ε / 2) ≤ max C0 0 * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hxle hC
  have f3 : ‖sumChi χ 1‖ ≤ ‖sumChi χ 1‖ * (n : ℝ) ^ ε := le_mul_of_one_le_right (norm_nonneg _) hy1
  have e4 : ((Nat.log 2 n : ℝ) + 1) * (max C0 0 * (n : ℝ) ^ (ε / 2))
      = max C0 0 * ((Nat.log 2 n : ℝ) * (n : ℝ) ^ (ε / 2)) + max C0 0 * (n : ℝ) ^ (ε / 2) := by ring
  have e5 : (‖sumChi χ 1‖ + max C0 0 * (2 / ε / Real.log 2 + 1)) * (n : ℝ) ^ ε
      = ‖sumChi χ 1‖ * (n : ℝ) ^ ε + max C0 0 * (2 / ε / Real.log 2 * (n : ℝ) ^ ε)
        + max C0 0 * (n : ℝ) ^ ε := by ring
  linarith

/-- The twisted block bound and `F_χ(n) = O(n^ε)` are the same statement. -/
theorem twistBlockBoundEps_iff_twistFBoundEps (χ : DirichletCharacter ℂ N) :
    TwistBlockBoundEps χ ↔ TwistFBoundEps χ :=
  ⟨twistFBoundEps_of_twistBlockBoundEps χ, twistBlockBoundEps_of_twistFBoundEps χ⟩

/-- **GRH for a primitive character from the twisted block bound.** -/
theorem grhChi_of_twistBlockBoundEps {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (h1 : χ ≠ 1)
    (hB : TwistBlockBoundEps χ) : GRHChi χ :=
  grhChi_of_twistFBoundEps hχ h1 (twistFBoundEps_of_twistBlockBoundEps χ hB)

/-- **GRH for every character `χ ≠ 1` from the twisted block bound of its primitive character.** -/
theorem grhChi_of_twistBlockBoundEps_any (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : TwistBlockBoundEps χ.primitiveCharacter) : GRHChi χ :=
  grhChi_all_of_twistFBoundEps χ hχ (twistFBoundEps_of_twistBlockBoundEps _ hB)

/-- **All characters of a modulus, each from its own bound.** -/
theorem grhChi_mod_of_psiChiBoundEps_any (h : ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 → PsiChiBoundEps χ) :
    ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 → GRHChi χ :=
  fun χ hχ => grhChi_of_psiChiBoundEps_any χ hχ (h χ hχ)

end AST.LEFM.RH
