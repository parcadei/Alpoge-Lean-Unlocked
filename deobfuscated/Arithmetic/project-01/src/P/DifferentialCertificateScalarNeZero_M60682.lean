import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.MemAdjointIffLatticePair_M02552
import P.PadicComplexRealization_M04784
import P.CenteredNormSum_M40356
import P.PrimeQuotientSubstitutionRelations_M39144

namespace PlaneCurveParametrizationData.compatible_derivation

open int_106 DualLieFrames is_dependent_over_set ComplexArithmetic.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : Equ_100} [NumberField M] {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100} {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)}
  {e₀ : Alg_100 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}

theorem differential_certificate_scalar_ne_zero (m : PadicComplexRealization e₀ Ω c E θ) : c ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_nonzero_norm_translate m.sg le_rfl
  obtain ⟨b, -, hb⟩ := hj 0
  rw [zero_add, m.exists_rational_intertwiner_of_weight_vanishing] at hb
  exact left_ne_zero_of_mul hb

theorem theta_product_addition (m : PadicComplexRealization e₀ Ω c E θ) (a : Fin 4 → auxiliary_index_type n) :
    2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : FiniteRelationWitnesses n 2, E (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j)) * ∏ i, θ (a i + exists_coordinate_slice_degree_lt_three b) := by
  have : _ * ∏ i : Fin 4, _ = ∑ b, _ * ∏ i : Fin 4, _ := centered_norm_sum m.sg two_ne_zero a
  simp only [m.exists_rational_intertwiner_of_weight_vanishing, ← m.ex, Pi.zero_apply, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
  refine e₀.injective ?_
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum, Nat.cast_ofNat] using
    mul_left_cancel₀ (pow_ne_zero _ (differential_certificate_scalar_ne_zero m)) this

end PlaneCurveParametrizationData.compatible_derivation
