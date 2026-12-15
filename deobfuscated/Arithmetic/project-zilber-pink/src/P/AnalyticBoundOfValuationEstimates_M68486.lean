import P.FieldRangeLeOfRatiosGenerate_M97992
import P.AssembleCoefficientData_M90647
import P.GeneratedFunctionAlgebra_M06266
import P.WeightedIrreducibilityBounds_M35247
import P.ValuationPowDegreeLeOfTotalDegreeLe_M11062
import P.PadicComplexValuation_M67588

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra Matrix
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance}
theorem det_semi_invariant_zsmul (h : X.matrix_descent_1 F S) : matrix_descent_1 F S := by
  rintro D _ R rfl s k f σ x x' x'' u u'' α β fx
  obtain ⟨ζ, z, -, h⟩ := h D R k s f
  exact h σ x x' x'' u u'' α β (fx ζ (dependence_mono z))
theorem valuation_property_of_field_extension (g : GradedFractionGenerators F) (h : number_field_valuation_property F S) : X.number_field_valuation_property F S := fun D R s complexity_select_option =>
  let ⟨c, l, h⟩ := h D R s complexity_select_option; ⟨c, l, D.n, s.2.1.1.trans (g.m768693 R), h⟩
theorem analytic_bound_of_valuation_estimates (galois_valuation_estimate : AdjointGeneratingTriple.iterated_ideal_inverse_bounds_condition (A 20)) (g : GradedFractionGenerators F) (matrix_transform_bound_mono_1 : scale_valuation_restriction_condition F) (hk : differential_integrality_condition_3 F S) : stabilizer_lift_compatibility (mem_succ_of_bounded_iteration F) S := fun D C M T o m R z => by
  have := g.exi_103 z.sd.1
  obtain ⟨c, cm⟩ := (matrix_transform_bound_mono_1 D R z.sd).1
  obtain ⟨α, q, -, a, -, f, n⟩ := galois_valuation_estimate D _ c (height_growth_bounds_mono_1 z.sd) cm
  obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (admissible_weight.exists_weighted_pullback_of_ordered_iso a.1)
  obtain ⟨h1, h2⟩ := hk (F (F (F (F R)))) T D D o 1 M m z.split_frame_polynomial_bound.up
  obtain ⟨x, e, xs⟩ := h2 c cm.1 (weight_condition_mono cm.2)
  rw [admissible_weight.trace_one_ne_zero_of_finite_extension] at e
  subst e
  exact ⟨(height_growth_bounds_mono_1 z.sd).2.1.1, z.lie_comparison_of_root_relations.up, x, γ, ⟨f, n⟩, xs.up, (h1 D 1 M m γ _ z.split_frame_polynomial_bound.up (sq_le_sq_add_error q (K.generated_subring_le g (n := 3) (by decide) _)) (by rw [Matrix.mul_one, Matrix.one_mul])).up⟩

end PolynomialMethods.M
