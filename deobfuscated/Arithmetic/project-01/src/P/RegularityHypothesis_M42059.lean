import P.HeightBoundMono_M01867
import P.ComputableUniformBounds_M02318
import P.PolynomialDimensionBound_M41282
import P.PermutedCoordinateMatrix_M68816

namespace w_arith.AbelianHeights_1

def regularity_hypothesis_1 : Prop :=
  ∀ g : ℕ, NumberFieldEmbeddings_1.core_dimension_bound_1 g 2 (NumberFieldEmbeddings_1.core_dimension_bound g) ≤ RealPolynomialCoordinates.ack_add_five 10 g

def comparison_hypothesis_11 : Prop :=
  ∀ g : ℕ, NumberFieldEmbeddings_1.polynomial_dimension_bound g ≤ RealPolynomialCoordinates.ack_add_five 10 g

def compatibility_hypothesis_6 : Prop :=
  ∀ g M : ℕ, NumberFieldEmbeddings_1.ran_100 g M ≤ RealPolynomialCoordinates.ack_add_five 10 (g + M)

end w_arith.AbelianHeights_1
