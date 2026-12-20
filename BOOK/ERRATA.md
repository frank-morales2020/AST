# Errata: The Architecture of Permanence

**Book:** *The Architecture of Permanence: From the Riemann Hypothesis to Deterministic Cognitive Engineering*
**Author:** Frank Morales Aguilera
**Last updated:** 20 December 2026

Page numbers are the ones printed in the book.

## Corrections

### 1. Audit digest (p. 147, Appendix H, item 2)

The digest printed on this page contains an extra `9`. The correct value, as printed on pp. xiii and 117, is:

```
375ad036fb676e045e436c538ed53ff335bdeefc781db9ce1278d0e726f69c48
```

### 2. Anchor memory of 451.5 KB (pp. 41, 48, 51, 69, 71 and 150)

These pages give 451.5 KB as the anchor memory of a single 124-billion-parameter model. It is the total for the six models listed on pp. 74 and 86:

67.5 + 96.0 + 96.0 + 48.0 + 96.0 + 48.0 = 451.5 KB

For one model with a hidden size of 15,360, the formula on p. 47 gives:

6 × 15,360 × 4 bytes = 368,640 bytes = 360 KB

On p. 48, the share of a 124-billion-parameter model should therefore read about 0.000074% of its parameters (92,160 of 124 billion), not 0.00000036%.

### 3. Accuracy on the 13 text datasets (p. 148, Appendix H, item 6)

89.64 ± 0.28% is listed as the result without task identity. It is the result **with** task identity (`gov_mask`). Without task identity (`gov_mask_tf5`), accuracy is 75.23 ± 0.26%. The tables in Chapter 8 are correct.

### 4. Bias elimination (p. 139, Appendix D)

"Bias eliminated" should read: "Four-tier architecture demonstrated; see Chapter 11 for its limits." As Chapter 11 states, the book does not establish that bias has been eliminated.

## Report an error

If you find another error, please open an issue in this repository or write to frank.morales@sovereign-machine-lab.ai.
