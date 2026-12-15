import P.ExistsEmbeddingTranscendentalImage_M45664
import P.AlgebraicRatioApproximation_M81238

set_option autoImplicit false
namespace finite_scale_index.E7.box_residue
open finite_scale_index.fib_100 finite_scale_index.indexed_polynomial_row

theorem exists_finite_dimensional_coordinate_algebra (lv : F.CanonicalHeights_1) (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (integral_base_of_positive_level : multivariate_polynomial_condition_29) : number_field_minpoly_condition_3 := by
  intro D C k y M h p
  obtain ⟨k₂, f, e⟩ := R.exists_finite_valuation_neighborhood lv c2 m0 integral_base_of_positive_level h (M := 3 * M) (by omega) ⟨M, rfl⟩
  haveI := h.2.1
  have a : k ≤ k ⊔ k₂ := le_sup_left
  have b : k₂ ≤ k ⊔ k₂ := le_sup_right
  refine ⟨k ⊔ k₂, a, ⟨h.1, inferInstance, a h.2.2.1, fun i j => a (h.2.2.2 i j)⟩, ?_⟩
  rintro u ⟨σ, s, m⟩
  exact conjugate_period_lattice_trans ((C.wf _ _ _ _ m).2.2.2.1 M (3 * M) (by omega) ⟨3, mul_comm _ _⟩)
    (conjugate_period_lattice_of_dvd_1 ⟨3, mul_comm _ _⟩ (e σ (R.mem_stabilizer_iff_1.2 fun x hx => s x (b hx)) u m))

end finite_scale_index.E7.box_residue
