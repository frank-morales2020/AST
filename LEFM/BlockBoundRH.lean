import AST.VonKochRH

/-!
# AST.LEFM — RH ⟺ `BlockBoundEps` ⟺ `FBoundEps` (version 31)

`psiBoundEps_of_RH` (V29) and `blockBoundEps_of_psiBoundEps` (V15) give RH ⟹ `BlockBoundEps`; with
`riemannHypothesis_of_blockBoundEps` (V14) this is an equivalence, and with `blockBoundEps_iff_FBoundEps` (V15) the
same holds for `FBoundEps`. The blueprint `RHConverseBlueprint.lean` is retired. These are reformulations of RH;
no side is proved.
-/

namespace AST.LEFM.RH

/-- **RH ⟹ `BlockBoundEps`**: the block bound, for every `ε > 0`. -/
theorem blockBoundEps_of_RH (hRH : RiemannHypothesis) : BlockBoundEps :=
  blockBoundEps_of_psiBoundEps (psiBoundEps_of_RH hRH)

/-- **RH ⟺ `BlockBoundEps`**, both directions in Lean. -/
theorem riemannHypothesis_iff_blockBoundEps : RiemannHypothesis ↔ BlockBoundEps :=
  ⟨blockBoundEps_of_RH, riemannHypothesis_of_blockBoundEps⟩

/-- **RH ⟺ `FBoundEps`**: `F(n) = O(n^ε)` for every `ε > 0`. -/
theorem riemannHypothesis_iff_FBoundEps : RiemannHypothesis ↔ FBoundEps :=
  riemannHypothesis_iff_blockBoundEps.trans blockBoundEps_iff_FBoundEps

end AST.LEFM.RH
