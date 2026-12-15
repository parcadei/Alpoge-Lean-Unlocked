import P.PrimeComputability_M12069
import P.ReindexSigmaOfAdmissible_M33904
import P.ApproximateTranslationWeightBound_M81696
import P.HypersurfaceBoundOfJacobian_M91374
import P.ExistsPolynomialRelationsOfIntegral_M19015

namespace ind_102

theorem exists_effective_embedding : ∃ (_ : Primcodable Alg_100) (_ : val_166.ComputableAlgebraicArithmetic) (e : MarkedSubalgebraFamily) (ε : Alg_100 →+* ℂ),
    EffectiveForm_1 e ∧ BoundedCoefficientFamily ε := by
  obtain ⟨_, h⟩ := exists_computable_algebraic_arithmetic_1 prime_computability_2
  obtain ⟨e, he⟩ := approximate_translation_weight_bound prime_computability_2 computable_ring_of_algebraic_arithmetic
  obtain ⟨ε, hε⟩ := exists_embedding_of_subset
  exact ⟨_, h, e, ε, ⟨h.add, h.mul, computable_ring_of_algebraic_arithmetic, he⟩, hε⟩

end ind_102
