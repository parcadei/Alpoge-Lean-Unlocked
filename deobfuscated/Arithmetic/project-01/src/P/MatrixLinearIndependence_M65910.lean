import P.ExistsBoundedDegreeMap_M97223
import P.ExistsSimultaneousValuationWitness_M73976

open scoped ComplexOrder

namespace SmoothHypersurfaces_1

theorem matrix_linear_independence_2 : vector_family_size_laws_and_bound := fun _ _ _ _ x => ⟨(Complex.nonneg_iff.1 (Matrix.posSemidef_gram ℂ x).det_nonneg).1,
  fun h => (Complex.pos_iff.1 (Matrix.posDef_gram_iff_linearIndependent.2 h).det_pos).1,
  fun g => (congrArg Complex.re (nondegenerate_matrix_conditions.exists_simultaneous_valuation_witness x g)).trans (Complex.re_ofReal_mul _ _), fun _ h => (Complex.re_le_norm _).trans (nondegenerate_matrix_conditions.bound x h)⟩

end SmoothHypersurfaces_1
