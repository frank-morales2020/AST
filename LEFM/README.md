# AST.LEFM — Lean 4 Library

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25013360.svg)](https://doi.org/10.5281/zenodo.25013360)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.0--rc2-blue.svg)](https://lean-lang.org/)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

**AST.LEFM** (*Arithmetic Spectral Theory with the Laplace–Euler–Fourier–Mellin operator*) is a Lean 4 formalization built on a single finite Euler operator over the six-prime kernel $R = \{2, 3, 5, 7, 11, 13\}$:

$$E(s) = \prod_{p \in R} (1 - p^{-s})^{-1}$$

The library contains **541 audited main theorems** (95 in the core library and 446 across the RH, GRH, classical, and bridge layers). Every theorem compiles with zero `sorry` statements and depends strictly on Lean's three standard axioms: `propext`, `Classical.choice`, and `Quot.sound`. That count is of audited main statements; counting every declaration instead, including the helper lemmas supporting them, the 49 modules in this folder hold 682 theorems, or 723 theorems and lemmas together.

---

## Core Contributions

1. **One Six-Prime Kernel for Two Problems**
   - Splits $\zeta(s) = E(s)\mathcal{T}(s)$ on $\mathrm{Re} s \gt 0$, locating every nontrivial zero in the tail $\mathcal{T}(s) = \zeta(s)/E(s)$.
   - Proves sharp critical-line bounds $0.1120 \le \lvert E(\tfrac{1}{2} + it)\rvert  \le 46.5426$, where the upper bound is attained at $s = \tfrac{1}{2}$ and the lower bound is the exact Kronecker infimum.

2. **Green–Tao Singular Series Enclosures ($s = 1$)**
   - Proves that the local factors $\beta_p(k)$ of the Hardy–Littlewood singular series $\mathfrak{S}_k$ factor through $E(1) = \frac{1001}{192}$.
   - Encloses $\mathfrak{S}_k$ from both sides via truncations, yielding $\mathfrak{S}_3 \approx 1.320323$, $\mathfrak{S}_4 \approx 2.85824$, $\mathfrak{S}_5 \approx 4.1512$, and $\mathfrak{S}_6 \approx 10.1317$.

3. **Bidirectional Equivalences & Exponent Ladder**
   - Formalizes both directions of key equivalences: $\text{RH} \iff \psi(x) = x + O(x^{1/2+\epsilon}) \iff \text{BlockBoundEps} \iff \text{analytic continuation of } -\zeta'/\zeta \text{ to } \mathrm{Re} s \gt \tfrac{1}{2}$.
   - Establishes the exponent ladder and converse across every rung $\theta \in [\tfrac{1}{2}, 1]$ for $\zeta(s)$ and every Dirichlet $L$-function $L(s, \chi)$ ($\chi \neq 1$).

4. **Unconditional Classical Theory (V33)**
   - Proves the Prime Number Theorem $\psi(x) = x + o(x)$ and $\psi(x, \chi) = o(x)$ in the ladder, Landau's lemma (zero-free and with zeros), de la Vallée Poussin zero-free regions, and the classical error term $O(x e^{-c\sqrt{\log x}})$ for $\zeta$ and every $L(s, \chi)$.
   - Formalizes seven classical consequences of RH in Lean (unconditional where known, and with explicit RH/GRH or Bach-bound hypotheses otherwise).

5. **Machine-Checked Bridge to `grh-compact` (V34)**
   - Connects `AST.LEFM` with [`grh-compact`](https://github.com/lsernau/grh-lean) (Alpöge with Claude; compact edition by Sernau et al.) in a unified Lake project, discharging the half-plane hypothesis to obtain 12 unconditional theorems—including von Koch's bound, the $\epsilon$-form prime-block bound, GRH for every $\chi \neq 1$, and RH prime-gap bounds. *(The proof of RH and GRH belongs to `grh-compact`; `AST.LEFM` provides the machine-checked passage to its classical consequences.)*

---

## Files in `LEFM/` (49 Lean Modules)

| File | Description |
| :--- | :--- |
| `LEFM.lean` | Core Euler operator and Green–Tao factorization through $E(1) = 1001/192$ (namespace `GreenTao`, 15 theorems) |
| `GreenTaoBridge.lean` | Identifies `L1Factor` with the kernel at $s = 1$: $E_R(1) = 1001/192$ (4 theorems) |
| `GreenTaoBounds.lean` | Two-sided truncation enclosures of the singular series $\mathfrak{S}_k$ (`greenTao_truncation_enclosure`, 16 theorems) |
| `RHTail.lean` | Kernel/tail factorization, zero transfer, half-strip reduction, critical-line bounds |
| `RHSharp.lean` | Sharpness of the upper kernel bound at $s = 1/2$ |
| `RHFrontier.lean` | 3-4-1 trigonometric inequality, tail nonvanishing on $\mathrm{Re} s \ge 1$, `RHUpTo T` |
| `RHConnes.lean` | Connes' cutoff $c = 13$ identification with $R$ and $E(s)$ |
| `RHCertify.lean` | Schur complement step for certified Weil positivity |
| `RHPartition.lean` | Half-window inequality and Euler product splitting over prime blocks |
| `RHSets.lean` | Disjoint partition of primes into $R$ and tail blocks |
| `RHLedger.lean` | Explicit-formula ledger bookkeeping, monotonicity, and non-overspend bounds |
| `RHBlockBound.lean` | Prime-block deviation algebra and `BlockBound C` definition |
| `RHZeroFree.lean` | Analytic continuation of $-\zeta'/\zeta$ to $\mathrm{Re} s \gt 1/2 \implies \text{RH}$ |
| `RHSqrtSum.lean` | Telescoping bound $\lvert 2\sqrt{n} - \sum_{k \le n} k^{-1/2}\rvert  \le 2$ |
| `RHChebyshev.lean` | Dyadic chain bound $\lvert F(n)\rvert  = O(\log^3 n)$ from `BlockBound C` |
| `RHContinuation.lean` | Mellin continuation of $-\zeta'/\zeta$ and `BlockBound C → RiemannHypothesis` |
| `RHBlockBoundEps.lean` | Weaker $\epsilon$-form block bound `BlockBoundEps → RiemannHypothesis` |
| `RHConverse.lean` | Equivalence `BlockBoundEps ↔ FBoundEps` |
| `RHPartialSum.lean` | Summation by parts: $\psi(x) = x + O(x^{1/2+\epsilon}) \implies \text{RH}$ |
| `GRHContinuation.lean` | $F_\chi(n) = O_\epsilon(n^\epsilon) \implies L(s, \chi) \neq 0$ for $\mathrm{Re} s \gt 1/2$ ($\chi \neq 1$) |
| `GRHPartialSum.lean` | Complex summation by parts from $\psi(x, \chi) = O_\epsilon(x^{1/2+\epsilon})$ |
| `GRHFunctional.lean` | Functional equation reflection for primitive characters $\chi \neq 1$ |
| `GRHAll.lean` | Extension of GRH reduction from primitive $\chi^*$ to all $\chi \neq 1$ |
| `GRHTransfer.lean` | Twisted prime-sum transfer and twisted block-bound equivalence |
| `GRHTheta.lean` | Exponent ladder ($\theta \in [0, 1]$), critical strip confinement, and ladder exponent $\Theta(\chi)$ |
| `RHZeroRegion.lean` | Twisted 3-4-1 inequality and de la Vallée Poussin reduction from three bounds |
| `RHZeroRegionChar.lean` | Pole bound for $-\zeta'/\zeta$ and zero-free regions for $\zeta$ and $L(s, \chi)$ |
| `LandauZeroFreeDisc.lean` | Landau's lemma on a zero-free disc ($\lvert f'/f(s_0)\rvert  \le 2M/r$) |
| `PsiPNT.lean` | Prime Number Theorem $\psi(x) = x + o(x)$ and $\psi(x, \chi) = o(x)$ in the ladder |
| `PsiPNTBridge.lean` | Bridge between Mathlib's `vonMangoldt` and AST definitions |
| `RHEquiv.lean` | Bidirectional equivalence $\text{RH} \iff -\zeta'/\zeta$ continues to $\mathrm{Re} s \gt 1/2, s \neq 1$ |
| `ZetaGrowth.lean` | Euler–Maclaurin continuation terms $g_n(s)$ for $\zeta(s)$ |
| `ZetaGrowthCont.lean` | Continuation of $\zeta(s)$ to $\mathrm{Re} s \gt 1/2$ and growth bound $\zeta(\sigma + it) = O(\lvert t\rvert )$ |
| `LogDerivRH.lean` | Bound $\zeta'/\zeta(s) = O(\lvert t\rvert ^\epsilon)$ on $\sigma \ge 1/2 + \epsilon$ under RH |
| `PsiVonKoch.lean` | Smoothed Perron inversion and unsmoothing ($\zeta'/\zeta$ small $\implies \psi(x) = x + O(x^{1/2+\epsilon})$) |
| `VonKochRH.lean` | Bidirectional von Koch equivalence $\text{RH} \iff \psi(x) = x + O(x^{1/2+\epsilon})$ |
| `BlockBoundRH.lean` | Bidirectional equivalence $\text{RH} \iff \text{BlockBoundEps} \iff \text{FBoundEps}$ |
| `LadderConverse.lean` | Converse of the exponent ladder for $L(s, \chi)$ and low-zero compactness |
| `RHAudit.lean` | Kernel-checked statement and unfolding audit theorems for RH/GRH criteria |
| `ZetaLadder.lean` | Bidirectional exponent ladder for $\zeta(s)$ with RH as the bottom rung $\theta = 1/2$ |
| `LandauZeros.lean` | Landau's lemma with zeros and unconditional de la Vallée Poussin regions |
| `PNTError.lean` | Unconditional error term $O(x e^{-c\sqrt{\log x}})$ for $\psi(x)$ and $\psi(x, \chi)$ |
| `PrimeGapCore.lean` | Prime gap lemmas and Bertrand's postulate for real $x$ |
| `PrimeGapsRH.lean` | Prime in every $(x, x + K x^{1/2+\epsilon}]$ under RH |
| `PrimeGapsPNT.lean` | Unconditional prime in every $(x, x + K x e^{-c\sqrt{\log x}}]$ |
| `Consequence3.lean` | Miller's strong probable prime test and deterministic primality under Bach's bound |
| `Consequence6.lean` | Hilbert–Pólya spectral criterion and equivalence with real ordinates |
| `Consequence7.lean` | Incremental next-prime search bound under RH and stream cipher round-trip |
| `ArithmeticInterface.lean` | Interface deriving RH, GRH, block bounds, and gaps from `DirichletHalfPlaneInput` |

---

## Toolchains & Building

The modules in this folder import one another as `AST.*` (for example `import AST.VonKochRH`), so they build inside a Lake project whose library root is `AST/`. The complete project, with its `lean-toolchain`, `lakefile` and `lake-manifest.json`, is in the Zenodo deposit of version 30 ([`10.5281/zenodo.25013360`](https://doi.org/10.5281/zenodo.25013360)); the Colab notebook below sets it up automatically.

**Build test from GitHub:** [`AST_LEFM_GITHUB_TEST.ipynb`](https://github.com/frank-morales2020/AST/blob/main/AST_LEFM_GITHUB_TEST.ipynb) (opens in Colab) clones this folder, sets up the Lake project (Lean v4.37.0-rc2, Mathlib `0c200c9b`), and compiles all modules one at a time in import order. Recorded runs (9–10 Dec 2026): all modules built with 0 errors and 0 `sorry`; `#print axioms` on all 35 Green–Tao theorems gives 35/35 with standard axioms only.

**Numerical suite tied to these theorems:** [`QC_AST_LEAN_LINK_EXTENDED.ipynb`](https://github.com/frank-morales2020/AST/blob/main/QC_AST_LEAN_LINK_EXTENDED.ipynb) recomputes all ten kernel constants in exact rational arithmetic against the theorems that prove them (10/10 match), tests `greenTao_truncation_enclosure` out to $N = 10^6$, and sweeps each problem of `QC_AST.ipynb` across problem size. Its audit digest, `375ad036fb676e045e436c538ed53ff335bdeefc781db9ce1278d0e726f69c48`, hashes numerical results only and must match on any machine.

### 1. Main `AST.LEFM` Project (V1–V33)
- **Lean:** `leanprover/lean4:v4.37.0-rc2`
- **Mathlib:** `0c200c9b54fe785fbaeea52be8f47c60245788bc`

```bash
lake exe cache get
lake build
```

### 2. Combined `grh-compact` Bridge Project (V34)

* **Lean:** `leanprover/lean4:v4.35.0`
* **Mathlib:** `56a005855ea17e0b0958f73ec801ae140b0a1679`

The bridge is `ArithmeticInterface.lean`. It states the output of `grh-compact` as one hypothesis, `DirichletHalfPlaneInput` (word for word `grh-compact`'s `DirichletLNonvanishingRightOfHalf`), and proves from it RH, the ε-bounds for ψ, GRH for every χ ≠ 1, and consequences 2 and 7. It imports only Mathlib and AST.LEFM and does not modify `grh-compact`.

---

## Reproducibility & Certified Computation

* **End-to-End Colab Notebook:** [`GRH_AST_LEFM_FINAL.ipynb`](https://github.com/frank-morales2020/AST/blob/main/GRH_AST_LEFM_FINAL.ipynb) executes the Green–Tao core, the V32 RH/GRH layer, the V33 classical theorems and numerical checks (`ast_stages_test.py`), and the V34 `grh-compact` bridge (`test_ast_grh_bridge.py`) in a single reproducible session (`seed = 123`).
* **Python Dependencies (Numerical & Interval Certificates):** `mpmath`, `numpy`, and `python-flint` (Arb ball arithmetic).
* **Verified Numerical Ranges:**
  * All **200,000** nontrivial zeros of $\zeta(s)$ up to $T = 139,502.352242$ certified on the critical line via Arb + Turing's method.
  * All **5,466** zeros up to height $100$ across all **79** primitive Dirichlet characters of conductor $q \le 20$ (plus **3,027** zeros up to height $200$ for real primitive characters of conductor $q \le 30$).
  * Full Weil quadratic form certified strictly positive on every window up to $c = 9$ ($\log c \approx 2.20$) at 512-bit Arb precision.
  * Robin's inequality verified up to $10^9$, Li's criterion up to $\lambda_{200}$, explicit-formula ledgers up to $c = 10^7$, and prime-block deviations up to $X = 10^{11}$.

---

## Citation & Related Records

* **Main Preprint (Version 30):** Frank Morales Aguilera, *One Euler Kernel for Riemann and Green–Tao: Lean-Verified Equivalences, Unconditional Consequences and Certified Computation*, Zenodo (2026), [`10.5281/zenodo.25013360`](https://doi.org/10.5281/zenodo.25013360)
* **Companion Green–Tao Paper:** [`10.5281/zenodo.24856142`](https://doi.org/10.5281/zenodo.24856142)
* **Independent Audit of `grh-compact`:** [`10.5281/zenodo.24967354`](https://doi.org/10.5281/zenodo.24967354)
* **PNT in the Exponent Ladder & Twisted Scan to $10^{10}$:** [`10.5281/zenodo.24970645`](https://doi.org/10.5281/zenodo.24970645)

**Author:** Frank Morales Aguilera, BEng, MEng, SMIEEE — Sovereign Machine Laboratory (SOMALA), Montréal, Canada (`frank.morales@sovereign-machine-lab.ai` | ORCID: [`0009-0003-9528-0745`](https://orcid.org/0009-0003-9528-0745))
