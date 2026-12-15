import P.PointTransferHypotheses_M36082
import P.Tower_M04042
import P.InjectiveOfCompAlgebraMap_M08061

noncomputable section

open Polynomial w_arith.V

namespace w_arith.dyadic_derivation_condition.IntegralCoordinates_4

def torus_approximation_of_linear_maps {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : FieldValuedPoint K E) : FieldValuedPoint F E where
  A := z.A.comap ι
  φ := z.φ.comp (ι.restrict (z.A.comap ι) z.A fun _ h => h)

theorem restrict_point_val {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : FieldValuedPoint K E) (x : F) :
    (torus_approximation_of_linear_maps ι z).val x = z.val (ι x) := by
  by_cases h : ι x ∈ z.A
  · rw [val_eq_hom_of_mem z h, val_eq_hom_of_mem (torus_approximation_of_linear_maps ι z) (show x ∈ z.A.comap ι from h)]
    rfl
  · have h' : x ∉ (torus_approximation_of_linear_maps ι z).A := h
    simp only [FieldValuedPoint.val, h, h', dite_false]

theorem locally_scaled_valuation_map {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : FieldValuedPoint K E)
    (hz : LocallyScaledValuation z) : LocallyScaledValuation (torus_approximation_of_linear_maps ι z) := by
  intro a
  rcases hz (ι a) with h | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨show ι a⁻¹ ∈ z.A by rwa [map_inv₀], ?_⟩
    rw [restrict_point_val, map_inv₀, h']

end w_arith.dyadic_derivation_condition.IntegralCoordinates_4

namespace w_arith.dyadic_derivation_condition

theorem arithmetic_valuation_condition_is_satisfied : exists_locally_scaled_specialization := by
  intro F E _ _ _ _ r t θ P t₀ measure_parameter ht hgen hP hirr hθ scaled_root_bound h_loc_14836
  obtain ⟨K, _, _, z, ψ, hz, h_inj_64, hψ, norm_algebraic_embeddings_eq⟩ := IntegralCoordinates_4.tower_1 E r t₀
  obtain ⟨ρ, h_le_5125, hρ, h_loc_1999⟩ := norm_algebraic_embeddings_eq P measure_parameter hP scaled_root_bound h_loc_14836
  obtain ⟨ι, h_mem_2243, h_loc_1576⟩ := IntegralCoordinates_4.algebraic_specialization_of_independent_tuple_1 r t θ P ψ h_inj_64 ρ ht hgen hP hirr hθ
    (by rwa [IsRoot, eval_map] at hρ)
  refine ⟨IntegralCoordinates_4.torus_approximation_of_linear_maps ι z, IntegralCoordinates_4.locally_scaled_valuation_map ι z hz,
    show ι θ ∈ z.A from h_mem_2243 ▸ h_le_5125, ?_, fun i => ⟨show ι (t i) ∈ z.A from (h_loc_1576 i).symm ▸ (hψ _).1, ?_⟩⟩
  · rw [IntegralCoordinates_4.restrict_point_val, h_mem_2243, h_loc_1999]
  · rw [IntegralCoordinates_4.restrict_point_val, h_loc_1576, (hψ _).2, MvPolynomial.eval_X]

end w_arith.dyadic_derivation_condition
