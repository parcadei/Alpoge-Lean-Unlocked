import P.ExistsAlgebraicallyClosedLift_M01412
import P.ExistsHomogeneousExtension_M82765

section

noncomputable section

namespace ExplicitBounds_1.CountingFieldsBounds_1.field_counting_reduction

def genus_pairing_degree_budget (g : ℕ) : ℕ := g ^ g * (g + 1) + 2 * g + ArithmeticCoefficients.pairing_degree_bound g

end ExplicitBounds_1.CountingFieldsBounds_1.field_counting_reduction

end

end
