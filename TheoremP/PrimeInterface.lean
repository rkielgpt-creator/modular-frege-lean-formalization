module

public import TheoremP.PrimeExplicit
public import TheoremP.PrimeAbsorption

@[expose] public section

/-!
# The strengthened asymptotic interface

The existing definition with the wider range is exposed under the requested
name. Only the upper bound on β changes. The exponent in the conclusion is
unchanged. This module can be imported without the final theorem wrapper.
-/

namespace TheoremP

/-- Plancherel with β < 1/2 − 2α and decay exponent 1/2 − 3α. -/
abbrev Plancherel' : Prop := PlancherelPrime

/-- Closed proof from the fixed-size bound and the parameter comparison. -/
theorem plancherel' : Plancherel' :=
  plancherelPrime_of_explicit plancherelPrimeExplicit_proof

end TheoremP
