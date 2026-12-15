import P.OrthogonalTripotentDecomposition_M32657
import P.AdjointSubEqSmulImaginaryUnit_M99945
set_option autoImplicit false

namespace UniformBounds_1.ValuationMatrixData
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

theorem rel (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) : UniformBounds_1.siegel_family_number_field_valuation_condition := by
  intro k F L _ _ _ _ _ _ _ _ σ τ _ _ _ _ z D D' e f f' hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have integral_projection_criterion := tag_map_of_disjoint_indices f.tb f.dual f'.dual hF
  refine ⟨integral_projection_criterion, fun O o m g γ => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, h⟩
    have key : ∃ w : τ → L, (∀ i, w i ∈ O) ∧ O.valuation (eval_complexity_bound D u) ≤ O.valuation (eval_complexity_bound D' w) := by
      rcases dvd_of_locally_bounded_ratio F L f'.fg τ (z ∘ e) D' f' O o with a | ⟨w, i, exists_monic_division_degree_bound, un⟩
      · obtain ⟨w, hw, q⟩ := a (eval_complexity_bound D u)
        exact ⟨w, hw, by rwa [one_mul, pow_one] at q⟩
      · refine ⟨w, (dvd_of_frequently_pow_dvd F L f'.fg τ O w i exists_monic_division_degree_bound).2.1, derivation_comparison_of_transcendence_basis f.tb f'.tb f.dual integral_projection_criterion hF O o.2 w exists_monic_division_degree_bound.1 (fun δ p q a ha => ?_) u hu⟩
        refine aev_100 F L f'.fg τ O w i (δ.restrictScalars ℤ) exists_monic_division_degree_bound un ?_ a trivial ha
        rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) _
        · exact p c
        · exact q j
    obtain ⟨w, hw, q⟩ := key
    exact ⟨w, hw, h.trans (mul_le_mul_right (pow_le_pow_left' q m) γ)⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨adjoint_sub_eq_smul_imaginary_unit e z u, fun i => ?_, by rwa [eval_complexity_change_coordinates f.dual integral_projection_criterion]⟩
    obtain ⟨x, rfl⟩ := (exi_112 e).surjective i
    rw [extend_along_embedding_apply]
    rcases x with j | b
    · exact hu j
    · obtain ⟨c, hc⟩ := hF b.1 b.2
      show z b.1 ∈ O
      rw [← hc]
      exact o.2 c

end UniformBounds_1.ValuationMatrixData
