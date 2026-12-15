import P.FieldValuedPoint_M38506
import P.NumberFieldValuationHypothesis_M82260
import P.OneMatrixAction_M60378
import P.ReducedPeriodMatrix_M26525
import P.AevalSmulOfIsHomogeneous_M16696
import P.VanishingOfCommonZeros_M18070

namespace AbelianSetting_1.SemiAbelianExtension.geometric_bounds_of_effective_coset_bounds

open Corollaries_1.LogCotangent_1 MvPolynomial

theorem integral_subset_monomial_estimate (number_field_valuation_condition_2 : number_field_valuation_hypothesis_2) {K : Ground_1} [NumberField K] {r n : ℕ}
    {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} (hρ : Homogeneous_1 ρ) {ω : HomogeneousCoefficientSystem ρ} (H : ω.CompleteProjectiveAdditionLaws)
    (span : ω.IntegralSubsetMonomials) (closed : ω.Closed_1) (height_ratio_le : ∀ m : ℕ, m ≠ 0 → ∀ p : H.FieldValuedPoint Algebraic_1, ∃ q, m • q = p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), ω.normalized_at o ζ := by
  classical
  have : IsAlgClosure K Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : SmoothHomogeneousPresentation := ⟨K, r, Fin n, ρ, hρ, ω, H, span, closed, Algebraic_1⟩
  obtain ⟨H₀, hc⟩ := number_field_valuation_condition_2 S ⊤ fun _ _ => trivial
  obtain ⟨N, hN, h_mem_577⟩ := SmoothHomogeneousPresentation.point_subgroup_condition.exists_smul_mem_bounded_closure S hc
  obtain ⟨-, -, -, K₀, _, _, _, _, Z, ⟨o, ξ, combine_arithmetic_bounds, int_109, -⟩, hloc⟩ := hc
  have szp_100 : ∀ p : S.G.FieldValuedPoint S.E, Z.Specialises_1 S.E p := fun p => by
    obtain ⟨q, rfl⟩ := height_ratio_le N hN p
    change N • q ∈ S.binary_witt_polynomials Z
    rw [hloc]
    exact h_mem_577 q trivial
  let L := IntermediateField.adjoin K (Set.range ξ)
  let ζ : Fin (r + 1) → L := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have com_102 : ∀ q : MvPolynomial (Fin (r + 1)) K, aeval ξ q = L.val (aeval ζ q) := fun q =>
    generating_point_extension_condition.aeval_comp_alg_hom L.val ζ q
  refine ⟨L, inferInstance, inferInstance, o, ζ, ⟨combine_arithmetic_bounds.1, Subtype.ext combine_arithmetic_bounds.2.1, fun i => ?_⟩, ?_, ?_⟩
  · exact L.val.injective (show L.val (aeval ζ (ρ i)) = L.val 0 by rw [map_zero, ← com_102]; exact combine_arithmetic_bounds.2.2 i)
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  intro L' _ _ P q m hq h0
  have h_mem_584 : aeval ξ q = 0 := by rw [com_102, h0, map_zero]
  have hE : ∀ p : S.G.FieldValuedPoint S.E, aeval p.1.rep q = 0 := by
    intro p
    have h_loc_22238 := szp_100 p (q.map (algebraMap K Algebraic_1)) m (hq.map _) (by
      obtain ⟨u, -, hu⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image int_109 (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep Z)
      rw [hu, generating_point_extension_condition.aeval_smul_of_is_homogeneous (hq.map _), aeval_map_algebraMap, h_mem_584, mul_zero])
    rwa [aeval_map_algebraMap] at h_loc_22238
  obtain ⟨o', x, hx, hPx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ P
  have hxq : aeval x q = 0 := by
    refine intermediate_number_field_bound_1.vanishing_of_common_zeros (E := Algebraic_1) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      obtain ⟨p, hp⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ (fun i => hy _ (.inl ⟨i, rfl⟩))
        ⟨o', hx.1, by rw [hyo]; exact one_ne_zero⟩
      obtain ⟨u, hu0, hu⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hp (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p)
      have := hE p
      rw [hu, generating_point_extension_condition.aeval_smul_of_is_homogeneous hq] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hu0)
  obtain ⟨u, -, hu⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hPx (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)
  rw [hu, generating_point_extension_condition.aeval_smul_of_is_homogeneous hq, hxq, mul_zero]

end AbelianSetting_1.SemiAbelianExtension.geometric_bounds_of_effective_coset_bounds
