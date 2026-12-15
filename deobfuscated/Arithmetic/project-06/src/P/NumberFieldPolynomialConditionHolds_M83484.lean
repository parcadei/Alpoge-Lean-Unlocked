import P.ExistsSIntegerToValuationSubring_M63483
import P.NestedPolynomialPartialDerivative_M18480
import P.BoundedRenameOfLe_M61226

namespace w_arith.RelativeForm_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses PolynomialFamilies

theorem number_field_polynomial_condition_holds_18 : bounded_polynomial_coordinates_and_derivatives := by
  intro k _ _ d g e N 𝓛 c a v ξ he h_loc_3428 hg hS wed_100 hξ ha
  have hr : 𝓛.s + finrank_add_one_of_cyclic_ker 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (polynomial_coordinate_space 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (rational_polynomial_data a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [finrank_add_one_of_cyclic_ker, Variants_1, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (binary_witt_polynomials 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (binary_witt_polynomials 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨finrank_add_one_of_cyclic_ker 𝓛 a ξ, binary_witt_polynomials 𝓛 a ξ, c, exi_109 𝓛 a ξ, tangent_1 𝓛 a ξ v, tangent_1 𝓛 a ξ v,
    fun z => .inr ((exists_weighted_enumeration 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, hr, rfl,
    binary_witt_polynomial_size_bound 𝓛 a ξ hg h_loc_3428 hξ, rfl, ?_, rfl, fun z => ⟨by simp [exi_109, shifted_polynomial_coordinates], fun j => by
      simp [tangent_1, directional_derivative_coordinates]⟩, exists_bounded_generic_point_polynomial 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := normalized_point_ne_zero ξ ha
      zero := fun i => presentation_relation_vanishes ξ c hS (exists_weighted_enumeration 𝓛 a ξ i)
      jacobian_ne_zero := generic_point_complement_jacobian ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => tangent_annihilates_presentation_relation ξ c wed_100 i (exists_weighted_enumeration 𝓛 a ξ m)
      exists_log_in_span := fun i j => rfl
      sequence_conditions := fun i => ⟨fun m => tangent_annihilates_presentation_relation ξ c wed_100 i (exists_weighted_enumeration 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }

end w_arith.RelativeForm_1
