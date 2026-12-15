module
public import P.IsEtalePolynomialPresentation_M20256

public section

namespace Corollaries_1

open AbcStatement_1

theorem prime_polynomial_criterion_2 : weierstrass_polynomial_identity_1 := by
  intro h_loc_21843 h_loc_24408 W p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun h => (h_loc_21843 W p h).1, fun h => (h_loc_24408 W p h).1⟩

end Corollaries_1
