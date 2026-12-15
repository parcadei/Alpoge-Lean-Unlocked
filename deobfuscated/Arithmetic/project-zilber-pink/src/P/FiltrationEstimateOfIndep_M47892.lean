module
public import P.ExistsBoundedEliminantOfInvariantFamil_M98009
public import P.ExistsScaledComparisonMaps_M34018
public import P.BinarySumComm_M19347
public import P.PowMulMemOfSpanMulLe_M99325

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.ContinuousPrimeMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M)

theorem equivariant_expansion_projective_family {y : M.F} (hy : ∀ γ, measurable_bounded_on_fundamental_interval p γ → AlgebraicCoordinateData B γ y) (σ : ℝ → OnePoint (ZMod p)) :
    equivariant_expansion_condition (projective_parameter_pairs B σ) y := by
  intro q hq
  have h_loc_8599 := (convex_projection_of_adjoint B σ).adj_100 q hq
  rcases hq with ⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩
  · have hei_103 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
    obtain ⟨hV, hV'⟩ := pair_decomposition_of_ne B ha hei_103
    refine elimination_data_of_nonneg h_loc_8599 ?_ ?_
    · change 0 ≤ matrix_family_bilinear_form y (V B a)
      rw [hV]
      exact bilinear_form_nonneg_add (hy a ha _).1 (hy a ha _).1
    · change 0 ≤ matrix_family_bilinear_form y (V' B a)
      rw [hV']
      exact bilinear_form_nonneg_add (hy a ha _).2 (hy a ha _).2
  · exact elimination_data_of_nonneg h_loc_8599 (hy b hb t).1 (hy b hb (exists_conjugate_correspondence t)).2

theorem generator_mem_constant_valuation {b : ℝ → ℝ≥0} (hb : measurable_bounded_on_fundamental_interval p b) (v : OnePoint (ZMod p)) :
    polynomial_expression_bound_map_of_monomials B b v ∈ valuation_tuple_compatibility (projective_parameter_pairs B fun _ => v) :=
  (convex_projection_of_adjoint B _).pow_mul_mem_of_span_mul_le (n' := hyp B b (exists_conjugate_correspondence v)) (Or.inr ⟨b, v, hb, fun _ _ => rfl, rfl⟩)

theorem vector_mem_valuation_tuple {a : ℝ → ℝ≥0} (ha : measurable_bounded_on_fundamental_interval p a) (σ : ℝ → OnePoint (ZMod p)) :
    V B a ∈ valuation_tuple_compatibility (projective_parameter_pairs B σ) :=
  (convex_projection_of_adjoint B σ).pow_mul_mem_of_span_mul_le (n' := V' B a) (Or.inl ⟨a, ha, rfl⟩)

theorem filtration_estimate_of_indep {a b d c : ℝ → ℝ≥0} (ha : measurable_bounded_on_fundamental_interval p a) (hb : measurable_bounded_on_fundamental_interval p b) (hd : measurable_bounded_on_fundamental_interval p d)
    (hc : measurable_bounded_on_fundamental_interval p c) (ω β : ℝ≥0) {y : M.F} (hy : ∀ γ, measurable_bounded_on_fundamental_interval p γ → AlgebraicCoordinateData B γ y) (v : OnePoint (ZMod p)) :
    (polynomial_expression_bound_map_of_monomials B (ω • a + d) v ⊞₂ V B (β • b + c)) ⊞₂ y =
      (ω • polynomial_expression_bound_map_of_monomials B a v ⊞₂ β • V B b) ⊞₂ ((polynomial_expression_bound_map_of_monomials B d v ⊞₂ V B c) ⊞₂ y) := by
  have hC := (convex_projection_of_adjoint B (fun _ => v)).valuation_pairing_cone
  have h1 : polynomial_expression_bound_map_of_monomials B (ω • a + d) v = ω • polynomial_expression_bound_map_of_monomials B a v ⊞₂ polynomial_expression_bound_map_of_monomials B d v := by
    show B.F (ω • a + d) (projective_line_vector_1 v) = ω • B.F a (projective_line_vector_1 v) ⊞₂ B.F d (projective_line_vector_1 v)
    rw [B.configuration_add_eq_union (ha.smul ω) hd (basis_add_smul_ne_zero v), B.map_smul_of_ne_zero ha ω (basis_add_smul_ne_zero v)]
  have h2 : V B (β • b + c) = β • V B b ⊞₂ V B c := by
    rw [valuation_add B (hb.smul β) hc, smul_vector B hb β]
  have x1 : ω • polynomial_expression_bound_map_of_monomials B a v ∈ valuation_tuple_compatibility (projective_parameter_pairs B fun _ => v) := hC.smul ω _ (generator_mem_constant_valuation B ha v)
  have deformed_anticommutator : polynomial_expression_bound_map_of_monomials B d v ∈ valuation_tuple_compatibility (projective_parameter_pairs B fun _ => v) := generator_mem_constant_valuation B hd v
  have map_zeta_ratio_inv_action : β • V B b ∈ valuation_tuple_compatibility (projective_parameter_pairs B fun _ => v) := hC.smul β _ (vector_mem_valuation_tuple B hb _)
  have determinant_product_equations_of_fintype : V B c ∈ valuation_tuple_compatibility (projective_parameter_pairs B fun _ => v) := vector_mem_valuation_tuple B hc _
  rw [h1, h2]
  have h4 : ω • polynomial_expression_bound_map_of_monomials B a v ⊞₂ polynomial_expression_bound_map_of_monomials B d v ⊞₂ (β • V B b ⊞₂ V B c) =
      ω • polynomial_expression_bound_map_of_monomials B a v ⊞₂ β • V B b ⊞₂ (polynomial_expression_bound_map_of_monomials B d v ⊞₂ V B c) := by
    rw [hC.indep_pair_reassoc x1 deformed_anticommutator (hC.box _ map_zeta_ratio_inv_action _ determinant_product_equations_of_fintype), ← hC.indep_pair_reassoc deformed_anticommutator map_zeta_ratio_inv_action determinant_product_equations_of_fintype, binary_sum_comm (polynomial_expression_bound_map_of_monomials B d v) (β • V B b),
      hC.indep_pair_reassoc map_zeta_ratio_inv_action deformed_anticommutator determinant_product_equations_of_fintype, ← hC.indep_pair_reassoc x1 map_zeta_ratio_inv_action (hC.box _ deformed_anticommutator _ determinant_product_equations_of_fintype)]
  rw [h4]
  exact valuation_tuple_compatibility.indep_pair_reassoc (hC.box _ x1 _ map_zeta_ratio_inv_action) (valuation_tuple_compatibility.local_derivation_defect_le (hC.box _ deformed_anticommutator _ determinant_product_equations_of_fintype)) (equivariant_expansion_projective_family B hy _)

theorem coordinate_data_specialization {γ d c : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hd : measurable_bounded_on_fundamental_interval p d) (hc : measurable_bounded_on_fundamental_interval p c)
    (h_ne_94 : ∀ μ, γ μ * d μ = 0) (h_lt_820 : ∀ μ, γ μ * c μ = 0) {y : M.F} (hy : ∀ γ, measurable_bounded_on_fundamental_interval p γ → AlgebraicCoordinateData B γ y)
    (v : OnePoint (ZMod p)) : AlgebraicCoordinateData B γ ((polynomial_expression_bound_map_of_monomials B d v ⊞₂ V B c) ⊞₂ y) := by
  have hei_103 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have has_matrix_derivative_at_ratio : ∀ μ, d μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact h_ne_94 μ
  have hc0 : ∀ μ, c μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact h_lt_820 μ
  refine AlgebraicCoordinateData.box (AlgebraicCoordinateData.box (algebraic_coordinates_of_disjoint hd hγ has_matrix_derivative_at_ratio v) ?_) (hy γ hγ)
  rw [(pair_decomposition_of_ne B hc hei_103).1]
  exact AlgebraicCoordinateData.box (algebraic_coordinates_of_disjoint hc hγ hc0 _) (algebraic_coordinates_of_disjoint hc hγ hc0 _)

theorem projective_weight_sum_zero_1 (N : Finset (OnePoint (ZMod p))) : projective_weight_sum_2 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((projective_weight_sum_le_sum_1 N _).trans (by simp)) (by positivity)

end com_125.Cone.ContinuousPrimeMeasures
