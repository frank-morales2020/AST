```markdown
# AST.LEFM — Lean 4 Library

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25013360.svg)](https://doi.org/10.5281/zenodo.25013360)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.0--rc2-blue.svg)](https://lean-lang.org/)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

**AST.LEFM** (*Arithmetic Spectral Theory with the Laplace–Euler–Fourier–Mellin operator*) is a Lean 4 formalization built on a single finite Euler operator over the six-prime kernel $R = \{2, 3, 5, 7, 11, 13\}$:

$$E(s) = \prod_{p \in R} (1 - p^{-s})^{-1}$$

The library contains **541 audited main theorems** (95 in the core library and 446 across the RH, GRH, classical, and bridge layers). Every theorem compiles with zero `sorry` statements and depends strictly on Lean's three standard axioms: `propext`, `Classical.choice`, and `Quot.sound`.

---

## Core Contributions

1. **One Six-Prime Kernel for Two Problems**
   - Splits $\zeta(s) = E(s)\mathcal{T}(s)$ on $\operatorname{Re} s > 0$, locating every nontrivial zero in the tail $\mathcal{T}(s) = \zeta(s)/E(s)$.
   - Proves sharp critical-line bounds $0.1120 \le |E(\tfrac{1}{2} + it)| \le 46.54$, where the upper bound is attained at $s = \tfrac{1}{2}$ and the lower bound is the exact Kronecker infimum.

2. **Green–Tao Singular Series Enclosures ($s = 1$)**
   - Proves that the local factors $\beta_p(k)$ of the Hardy–Littlewood singular series $\mathfrak{S}_k$ factor through $E(1) = \frac{1001}{192}$.
   - Encloses $\mathfrak{S}_k$ from both sides via truncations, yielding $\mathfrak{S}_3 \approx 1.320323$, $\mathfrak{S}_4 \approx 2.85824$, $\mathfrak{S}_5 \approx 4.1512$, and $\mathfrak{S}_6 \approx 10.1317$.

3. **Bidirectional Equivalences & Exponent Ladder**
   - Formalizes both directions of key equivalences: $\text{RH} \iff \psi(x) = x + O(x^{1/2+\epsilon}) \iff \text{BlockBoundEps} \iff \text{analytic continuation of } -\zeta'/\zeta \text{ to } \operatorname{Re} s > \tfrac{1}{2}$.
   - Establishes the exponent ladder and converse across every rung $\theta \in [\tfrac{1}{2}, 1]$ for $\zeta(s)$ and every Dirichlet $L$-function $L(s, \chi)$ ($\chi \neq 1$).

4. **Unconditional Classical Theory (V33)**
   - Proves the Prime Number Theorem $\psi(x) = x + o(x)$ and $\psi(x, \chi) = o(x)$ in the ladder, Landau's lemma (zero-free and with zeros), de la Vallée Poussin zero-free regions, and the classical error term $O(x e^{-c\sqrt{\log x}})$ for $\zeta$ and every $L(s, \chi)$.
   - Formalizes seven classical consequences of RH in Lean (unconditional where known, and with explicit RH/GRH or Bach-bound hypotheses otherwise).

5. **Machine-Checked Bridge to `grh-compact` (V34)**
   - Connects `AST.LEFM` with [`grh-compact`](https://github.com/lsernau/grh-lean) (Alpöge with Claude; compact edition by Sernau et al.) in a unified Lake project, discharging the half-plane hypothesis to obtain 12 unconditional theorems—including von Koch's bound, the $\epsilon$-form prime-block bound, GRH for every $\chi \neq 1$, and RH prime-gap bounds. *(The proof of RH and GRH belongs to `grh-compact`; `AST.LEFM` provides the machine-checked passage to its classical consequences.)*

---

## Repository Structure

| Module / File | Theorems | Description |
| :--- | :---: | :--- |
| `AST/LEFM.lean` | 95 | Core Euler operator, Green–Tao factorization & truncation enclosures (`GreenTao`, `GreenTaoBridge`, `GreenTaoBounds`) |
| `AST/RHTail.lean` | 11 | Kernel/tail factorization, zero transfer, half-strip reduction, critical-line bounds |
| `AST/RHSharp.lean` | 3 | Sharpness of the upper kernel bound at $s = 1/2$ |
| `AST/RHFrontier.lean` | 7 | 3-4-1 trigonometric inequality, tail nonvanishing on $\operatorname{Re} s \ge 1$, `RHUpTo T` |
| `AST/RHConnes.lean` | 3 | Connes' cutoff $c = 13$ identification with $R$ and $E(s)$ |
| `AST/RHCertify.lean` | 3 | Schur complement step for certified Weil positivity |
| `AST/RHPartition.lean` | 6 | Half-window inequality and Euler product splitting over prime blocks |
| `AST/RHSets.lean` | 4 | Disjoint partition of primes into $R$ and tail blocks |
| `AST/RHLedger.lean` | 11 | Explicit-formula ledger bookkeeping, monotonicity, and non-overspend bounds |
| `AST/RHBlockBound.lean` | 7 | Prime-block deviation algebra and `BlockBound C` definition |
| `AST/RHZeroFree.lean` | 12 | Analytic continuation of $-\zeta'/\zeta$ to $\operatorname{Re} s > 1/2 \implies \text{RH}$ |
| `AST/RHSqrtSum.lean` | 3 | Telescoping bound $|2\sqrt{n} - \sum_{k \le n} k^{-1/2}| \le 2$ |
| `AST/RHChebyshev.lean` | 4 | Dyadic chain bound $|F(n)| = O(\log^3 n)$ from `BlockBound C` |
| `AST/RHContinuation.lean` | 24 | Mellin continuation of $-\zeta'/\zeta$ and `BlockBound C → RiemannHypothesis` |
| `AST/RHBlockBoundEps.lean` | 11 | Weaker $\epsilon$-form block bound `BlockBoundEps → RiemannHypothesis` |
| `AST/RHConverse.lean` | 5 | Equivalence `BlockBoundEps ↔ FBoundEps` |
| `AST/RHPartialSum.lean` | 11 | Summation by parts: $\psi(x) = x + O(x^{1/2+\epsilon}) \implies \text{RH}$ |
| `AST/GRHContinuation.lean` | 16 | $F_\chi(n) = O_\epsilon(n^\epsilon) \implies L(s, \chi) \neq 0$ for $\operatorname{Re} s > 1/2$ ($\chi \neq 1$) |
| `AST/GRHPartialSum.lean` | 7 | Complex summation by parts from $\psi(x, \chi) = O_\epsilon(x^{1/2+\epsilon})$ |
| `AST/GRHFunctional.lean` | 12 | Functional equation reflection for primitive characters $\chi \neq 1$ |
| `AST/GRHAll.lean` | 7 | Extension of GRH reduction from primitive $\chi^*$ to all $\chi \neq 1$ |
| `AST/GRHTransfer.lean` | 11 | Twisted prime-sum transfer and twisted block-bound equivalence |
| `AST/GRHTheta.lean` | 61 | Exponent ladder ($\theta \in [0, 1]$), critical strip confinement, and ladder exponent $\Theta(\chi)$ |
| `AST/RHZeroRegion.lean` | 15 | Twisted 3-4-1 inequality and de la Vallée Poussin reduction from three bounds |
| `AST/RHZeroRegionChar.lean` | 9 | Pole bound for $-\zeta'/\zeta$ and zero-free regions for $\zeta$ and $L(s, \chi)$ |
| `AST/LandauZeroFreeDisc.lean` | 6 | Landau's lemma on a zero-free disc ($|f'/f(s_0)| \le 2M/r$) |
| `AST/PsiPNT.lean` | 9 | Prime Number Theorem $\psi(x) = x + o(x)$ and $\psi(x, \chi) = o(x)$ in the ladder |
| `AST/PsiPNTBridge.lean` | 7 | Bridge between Mathlib's `vonMangoldt` and AST definitions |
| `AST/ZetaGrowth.lean` | 7 | Euler–Maclaurin continuation terms $g_n(s)$ for $\zeta(s)$ |
| `AST/ZetaGrowthCont.lean` | 12 | Continuation of $\zeta(s)$ to $\operatorname{Re} s > 1/2$ and growth bound $\zeta(\sigma + it) = O(|t|)$ |
| `AST/RHEquiv.lean` | 4 | Bidirectional equivalence $\text{RH} \iff -\zeta'/\zeta$ continues to $\operatorname{Re} s > 1/2, s \neq 1$ |
| `AST/LogDerivRH.lean` | 4 | Bound $\zeta'/\zeta(s) = O(|t|^\epsilon)$ on $\sigma \ge 1/2 + \epsilon$ under RH |
| `AST/PsiVonKoch.lean` | 17 | Smoothed Perron inversion and unsmoothing ($\zeta'/\zeta$ small $\implies \psi(x) = x + O(x^{1/2+\epsilon})$) |
| `AST/VonKochRH.lean` | 3 | Bidirectional von Koch equivalence $\text{RH} \iff \psi(x) = x + O(x^{1/2+\epsilon})$ |
| `AST/BlockBoundRH.lean` | 3 | Bidirectional equivalence $\text{RH} \iff \text{BlockBoundEps} \iff \text{FBoundEps}$ |
| `AST/LadderConverse.lean` | 12 | Converse of the exponent ladder for $L(s, \chi)$ and low-zero compactness |
| `AST/ZetaLadder.lean` | 17 | Bidirectional exponent ladder for $\zeta(s)$ with RH as the bottom rung $\theta = 1/2$ |
| `AST/LandauZeros.lean` | 16 | Landau's lemma with zeros and unconditional de la Vallée Poussin regions |
| `AST/PNTError.lean` | 19 | Unconditional error term $O(x e^{-c\sqrt{\log x}})$ for $\psi(x)$ and $\psi(x, \chi)$ |
| `AST/PrimeGapCore.lean` | 5 | Prime gap lemmas and Bertrand's postulate for real $x$ |
| `AST/PrimeGapsRH.lean` | 3 | Prime in every $(x, x + K x^{1/2+\epsilon}]$ under RH |
| `AST/PrimeGapsPNT.lean` | 3 | Unconditional prime in every $(x, x + K x e^{-c\sqrt{\log x}}]$ |
| `AST/Consequence3.lean` | 5 | Miller's strong probable prime test and deterministic primality under Bach's bound |
| `AST/Consequence6.lean` | 4 | Hilbert–Pólya spectral criterion and equivalence with real ordinates |
| `AST/Consequence7.lean` | 4 | Incremental next-prime search bound under RH and stream cipher round-trip |
| `AST/ArithmeticInterface.lean` | 11 | Interface deriving RH, GRH, block bounds, and gaps from `DirichletHalfPlaneInput` |
| `Bridge/GrhCompact.lean` | 12 | Combined-project bridge discharging the hypothesis via `grh-compact` |

---

## Toolchains & Building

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

The V34 bridge (`AST/ArithmeticInterface.lean`, `Bridge/GrhCompact.lean`, and `Backport/Compat.lean`) builds alongside `grh-compact` without modifying `grh-compact` itself. See `test_ast_grh_bridge.py` and `ast-grh-bridge.zip` for automated setup, `#print axioms` auditing, and `leanchecker` replay.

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
* **PNT in the Exponent Ladder & Twisted Scan to $10^{10}$:** [`10.5281/zenodo.24970645`](https://www.google.com/search?q=https://doi.org/10.5281/zenodo.24970645)

**Author:** Frank Morales Aguilera, BEng, MEng, SMIEEE — Sovereign Machine Laboratory (SOMALA), Montréal, Canada (`frank.morales@sovereign-machine-lab.ai` | ORCID: [`0009-0003-9528-0745`](https://orcid.org/0009-0003-9528-0745))

```

```
