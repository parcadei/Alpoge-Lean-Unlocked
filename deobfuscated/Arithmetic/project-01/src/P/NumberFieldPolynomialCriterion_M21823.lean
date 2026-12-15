import P.ExplicitBounds_M91209
import P.ExistsCommonCoordinateIndexing_M89520

set_option autoImplicit false
namespace SmoothHypersurfaces_1

theorem number_field_polynomial_criterion_22 : number_field_polynomial_criterion := fun k E J _ _ _ _ _ _ p A _ τ κ _ a b hA h => by
  obtain ⟨q, z, M, X, h1, h2, h3, h4, h5, abv_100⟩ := ValuationRestriction.prime_specialization_of_uniformizer k E J (Fin (p + 1)) A (tendsto_of_flat_valuation_transfer τ) κ a b hA h
  have ne : ∀ i, (X i : E) ≠ 0 := fun i => by simpa using h1 i
  exact ⟨q, z, ⟨M, fun i => (X i : E) / X 0, div_self (ne 0), fun i => div_ne_zero (ne i) (ne 0), h2⟩, X, h3, h4, fun _ => rfl, fun W _ => h5 W, abv_100⟩

end SmoothHypersurfaces_1
