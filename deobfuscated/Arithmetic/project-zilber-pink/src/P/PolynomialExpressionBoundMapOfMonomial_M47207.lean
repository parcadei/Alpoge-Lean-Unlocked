module

public import P.AdjointRelationOfTraceSqEq_M13756

public import P.PowMulMemOfSpanMulLe_M99325

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

section Curves_1

variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

@[simp] theorem inv_fun_apply_projective_lift (v : OnePoint (ZMod p)) :
    Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p v) = v :=
  Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective v

theorem real_place_factor_congr_1 (h : ∀ v ∈ N, z v = z' v) : real_place_factor p N z s = real_place_factor p N z' s := by
  unfold real_place_factor
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
  simpa only [inv_fun_apply_projective_lift] using h u hu

theorem dist_place_factor_le_sum : dist (real_place_factor p N z s) (real_place_factor p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  unfold real_place_factor; refine (dist_finite_modification_le p _ _ _ _).trans_eq ?_; simp only [Finset.sum_map, inv_fun_apply_projective_lift]

theorem finite_point_modification_zero_1 : real_place_factor p N (fun _ => (0 : M.F)) s = 0 := by unfold real_place_factor; exact finite_point_modification_zero p _ _

theorem real_place_factor_congr (s') : isi_100 (real_place_factor p N z s) = isi_100 (real_place_factor p N z s') := by unfold real_place_factor; exact finite_modification_basepoint_independent p _ _ _ _

variable {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, HomogeneousEliminationData n n' (z v))

include hn hk

theorem homogeneous_elimination_real_place : HomogeneousEliminationData n n' (real_place_factor p N z s) := by
  refine (hn.filtration_split_iff _).1 (weighted_condition_finite_modification p _ _ _ hn fun v wed_100 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
  rw [inv_fun_apply_projective_lift]; exact (hn.filtration_split_iff _).2 (hk u hu)

theorem real_place_factor_translate (c : ℝ≥0) :
    real_place_factor p N (fun v => z v ⊞₂ c • n) s = real_place_factor p N z s ⊞₂ (N.card * c) • n := by
  unfold real_place_factor
  rw [finite_modification_add_smul p _ _ _ hn (fun v wed_100 => ?_) (fun _ => c), Finset.sum_const, Finset.card_map,
    nsmul_eq_mul]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
  rw [inv_fun_apply_projective_lift]; exact (hn.filtration_split_iff _).2 (hk u hu)

end Curves_1

section binary_value_condition_2

variable {s t : OnePoint (ZMod p)}

theorem projective_functional_self (s : OnePoint (ZMod p)) : projective_functional s (projective_line_vector_1 s) = 0 := by
  cases s <;> simp [projective_functional, projective_line_vector_1, coordinate_functional_apply_basis]

theorem projective_functional_ne_zero_1 (h : s ≠ t) : projective_functional s (projective_line_vector_1 t) ≠ 0 := by
  cases s <;> cases t <;> simp_all [projective_functional, projective_line_vector_1, coordinate_functional_apply_basis, sub_eq_zero, eq_comm]

theorem linear_independent_projective_vectors (h : s ≠ t) : LinearIndependent (ZMod p) ![projective_line_vector_1 s, projective_line_vector_1 t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [projective_functional_self, projective_functional_ne_zero_1 h.symm] using congrArg (projective_functional t) hab
  · simpa [projective_functional_self, projective_functional_ne_zero_1 h] using congrArg (projective_functional s) hab

theorem projective_functionals_linear_independent (h : s ≠ t) : LinearIndependent (ZMod p) ![projective_functional s, projective_functional t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [projective_functional_self, projective_functional_ne_zero_1 h] using LinearMap.congr_fun hab (projective_line_vector_1 t)
  · simpa [projective_functional_self, projective_functional_ne_zero_1 h.symm] using LinearMap.congr_fun hab (projective_line_vector_1 s)

end binary_value_condition_2

private theorem elimination_data_of_nonneg {n n' y : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (h1 : 0 ≤ matrix_family_bilinear_form y n)
    (h2 : 0 ≤ matrix_family_bilinear_form y n') : HomogeneousEliminationData n n' y := by
  have := hn.bilinear_le_adjoint_transform y; unfold HomogeneousEliminationData; linarith

variable (B : NormalizedActionData p M)

abbrev polynomial_expression_bound_map_of_monomials (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (projective_line_vector_1 s)

abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (projective_functional s)

def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)

def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (indexed_coordinate_functional p 0) ⊞₂ B.H γ (indexed_coordinate_functional p 1)

def change_box_modulus (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (polynomial_expression_bound_map_of_monomials B γ s ⊞₂ hyp B γ s)

abbrev base_field_image (x : B.M₀.F) : M.F := Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) x

private theorem linear_independence_map_add (x y : B.M₀.F) : base_field_image B (x ⊞₂ y) = base_field_image B x ⊞₂ base_field_image B y :=
  Fin_101.map_binary_sum _ _ x y

private theorem measure_map_smul (t : ℝ≥0) (x : B.M₀.F) : base_field_image B (t • x) = t • base_field_image B x :=
  Fin_101.map_cone_smul _ _ t x

include B in
theorem pairing_singleton_eq_integral : M.paired_integrals_eq_diagonal = 1 := NormalizedActionData.weight_integral_eq_double_sum B

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') {s t : OnePoint (ZMod p)}

include hγ

theorem eq_piecewise_filtration (d) : B.F γ d = base_field_image B ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).F d) := by
  unfold NormalizedActionData.F; exact dite_eq_left hγ

theorem bounded_weight_decomposition (φ) : B.H γ φ = base_field_image B ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).H φ) := by
  unfold NormalizedActionData.H; exact dite_eq_left hγ

theorem analytic_transform_apply : V B γ = base_field_image B (B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).V := by
  rw [V, eq_piecewise_filtration B hγ, eq_piecewise_filtration B hγ, ← linear_independence_map_add]; rfl

theorem valuation_eq_transfer_on_pair : V' B γ = base_field_image B (B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).V' := by
  rw [V', bounded_weight_decomposition B hγ, bounded_weight_decomposition B hγ, ← linear_independence_map_add]; rfl

theorem affine_equation_factorization (s) : change_box_modulus B γ s = base_field_image B ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).change_box_modulus s) := by
  rw [change_box_modulus, EquivariantVectorCovectorFamily.change_box_modulus, measure_map_smul, linear_independence_map_add, ← eq_piecewise_filtration B hγ, ← bounded_weight_decomposition B hγ]

theorem compatible_vector_covector_pair : Mri_100.compatible_ring_filtrations (V B γ) (V' B γ) := by
  rw [analytic_transform_apply B hγ, valuation_eq_transfer_on_pair B hγ]; exact Fin_101.compatible_pair_map_iff _ _ (EquivariantVectorCovectorFamily.compatible_vector_covector_pair _)

theorem compatible_pair_change_modulus (h : s ≠ t) : Mri_100.compatible_ring_filtrations (change_box_modulus B γ s) (change_box_modulus B γ t) := by
  rw [affine_equation_factorization B hγ, affine_equation_factorization B hγ]; exact Fin_101.compatible_pair_map_iff _ _ (EquivariantVectorCovectorFamily.compatible_pair_of_ne_1 _ h)

theorem change_box_add_half (s) : change_box_modulus B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = polynomial_expression_bound_map_of_monomials B γ s ∧
    change_box_modulus B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [affine_equation_factorization B hγ, analytic_transform_apply B hγ, valuation_eq_transfer_on_pair B hγ, polynomial_expression_bound_map_of_monomials, hyp, eq_piecewise_filtration B hγ, bounded_weight_decomposition B hγ, ← measure_map_smul, ← linear_independence_map_add,
    ← measure_map_smul, ← linear_independence_map_add, (EquivariantVectorCovectorFamily.change_box_add_half _ s).1, (EquivariantVectorCovectorFamily.change_box_add_half _ s).2]
  exact ⟨rfl, rfl⟩

include hγ' in
theorem homogeneous_elimination_transforms (s) : HomogeneousEliminationData (V B γ) (V' B γ) (change_box_modulus B γ' s) ∧ HomogeneousEliminationData (V B γ) (V' B γ) (polynomial_expression_bound_map_of_monomials B γ' s) ∧
    HomogeneousEliminationData (V B γ) (V' B γ) (hyp B γ' s) := by
  obtain ⟨h1, h2, h3⟩ := (B.B.local_sections_of_radial_contraction ⟨γ', hγ'⟩ ⟨γ, hγ⟩).weighted_conditions_of_theta_law s
  have k : ∀ {a}, Mri_100.weighted_witt_matrix_condition (B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).V (B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).V' a →
      HomogeneousEliminationData (V B γ) (V' B γ) (base_field_image B a) := fun h => ((compatible_vector_covector_pair B hγ).filtration_split_iff _).1 <| by
    rw [analytic_transform_apply B hγ, valuation_eq_transfer_on_pair B hγ]; exact (map_weighted_matrix_condition B.φ (B.eta_100 Unit)).2 h
  rw [affine_equation_factorization B hγ', polynomial_expression_bound_map_of_monomials, hyp, eq_piecewise_filtration B hγ', bounded_weight_decomposition B hγ']
  exact ⟨k h1, k h2, k h3⟩

theorem pair_decomposition_of_ne (h : s ≠ t) :
    V B γ = polynomial_expression_bound_map_of_monomials B γ s ⊞₂ polynomial_expression_bound_map_of_monomials B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have pr := fun u => (homogeneous_elimination_transforms B hγ hγ u).1
  have hz : change_box_modulus B γ s ⊞₂ change_box_modulus B γ t = 0 := compatible_pair_change_modulus B hγ h
  constructor
  · rw [← (change_box_add_half B hγ s).1, ← (change_box_add_half B hγ t).1, ray_translations_add (V B γ) _ _
      (HomogeneousEliminationData.pairing_add_of_complementary (compatible_vector_covector_pair B hγ) (pr s) (pr t)), hz, zero_box_add_1, add_halves, one_smul]
  · rw [← (change_box_add_half B hγ s).2, ← (change_box_add_half B hγ t).2, ray_translations_add (V' B γ) _ _
      (HomogeneousEliminationData.pairing_add_of_complementary ((binary_sum_comm _ _).trans (compatible_vector_covector_pair B hγ)) (pr s).symm (pr t).symm), hz,
      zero_box_add_1, add_halves, one_smul]

section Products

open Classical

include hγ'

theorem bilinear_generators_eq_integral (s t) :
    matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ s) (polynomial_expression_bound_map_of_monomials B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact NormalizedActionData.bilinear_form_eq_integral_mul B hγ hγ' (basis_add_smul_ne_zero s)
  · exact NormalizedActionData.bilinear_eq_zero_of_linear_independent B hγ hγ' (linear_independent_projective_vectors hst)

theorem pairing_eq_neg_integral (s t) :
    matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with hst
  · subst hst; exact NormalizedActionData.pairing_zero_of_chart_vanishes B hγ hγ' (projective_point_condition_2 s) (basis_add_smul_ne_zero s) (projective_functional_self s)
  · exact NormalizedActionData.theta_pairing_eq_ite B hγ hγ' (projective_point_condition_2 t) (projective_functional_ne_zero_1 (Ne.symm hst))

theorem bilinear_form_hyp (s t) :
    matrix_family_bilinear_form (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact NormalizedActionData.pairing_eq_integral_mul B hγ hγ' (projective_point_condition_2 s)
  · exact NormalizedActionData.bilinear_form_eq_zero_of_independent B hγ hγ' (projective_point_condition_2 s) (projective_point_condition_2 t) (projective_functionals_linear_independent hst)

theorem hyperbolic_pairings_eq_zero (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ s) (polynomial_expression_bound_map_of_monomials B γ' t) = 0 ∧
    matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ s) (hyp B γ' t) = 0 ∧ matrix_family_bilinear_form (hyp B γ s) (hyp B γ' t) = 0 := by
  have hint : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp [← NNReal.coe_mul, h0]
  rw [bilinear_generators_eq_integral B hγ hγ', pairing_eq_neg_integral B hγ hγ', bilinear_form_hyp B hγ hγ', hint, neg_zero]
  exact ⟨ite_self 0, ite_self 0, ite_self 0⟩

end Products

omit hγ in
def AlgebraicCoordinateData (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ matrix_family_bilinear_form y (polynomial_expression_bound_map_of_monomials B γ s) ∧ 0 ≤ matrix_family_bilinear_form y (hyp B γ s)

variable {B} {y y' : M.F}

theorem algebraic_coordinates_of_independence (h : B.independence_condition y) : AlgebraicCoordinateData B γ y := fun s =>
  ⟨le_of_eq ((NormalizedActionData.independence_condition.frame_vanishing_and_independence h hγ).1 _ (basis_add_smul_ne_zero s)).symm,
    le_of_eq ((NormalizedActionData.independence_condition.frame_vanishing_and_independence h hγ).2.1 _ (projective_point_condition_2 s)).symm⟩

include hγ' in
theorem algebraic_coordinates_of_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : AlgebraicCoordinateData B γ' (polynomial_expression_bound_map_of_monomials B γ s) := fun t =>
  ⟨le_of_eq (hyperbolic_pairings_eq_zero B hγ hγ' h0 s t).1.symm,
    le_of_eq (hyperbolic_pairings_eq_zero B hγ hγ' h0 s t).2.1.symm⟩

omit hγ in
theorem AlgebraicCoordinateData.box (h : AlgebraicCoordinateData B γ y) (h' : AlgebraicCoordinateData B γ y') : AlgebraicCoordinateData B γ (y ⊞₂ y') := fun s => by
  rw [matrix_family_pairing_comm, matrix_family_pairing_comm _ (hyp B γ s)]
  exact ⟨bilinear_form_nonneg_add (by rw [matrix_family_pairing_comm]; exact (h s).1) (by rw [matrix_family_pairing_comm]; exact (h' s).1),
    bilinear_form_nonneg_add (by rw [matrix_family_pairing_comm]; exact (h s).2) (by rw [matrix_family_pairing_comm]; exact (h' s).2)⟩

omit hγ in
private theorem bilinear_form_change_modulus_nonneg (h : AlgebraicCoordinateData B γ y) (s : OnePoint (ZMod p)) : 0 ≤ matrix_family_bilinear_form y (change_box_modulus B γ s) := by
  rw [change_box_modulus, matrix_family_bilinear_form_smul_right]; exact mul_nonneg (by positivity) (bilinear_form_nonneg_add (h s).1 (h s).2)

omit hγ in
private theorem cartier_image_zero :
    exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  simp [exists_intermediate_field_with_indep_generators]

omit hγ in
private theorem exists_fixed_frame_representative :
    exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  simp [exists_intermediate_field_with_indep_generators]

omit hγ in
private theorem exists_invariant_frame_representative :
    exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p OnePoint.infty = (OnePoint.infty : OnePoint (padic_matrix_set_transform p)) := rfl

theorem AlgebraicCoordinateData.homogeneous_elimination_transforms (h : AlgebraicCoordinateData B γ y) : HomogeneousEliminationData (V B γ) (V' B γ) y := by
  obtain ⟨hV, hV'⟩ := pair_decomposition_of_ne B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine elimination_data_of_nonneg (compatible_vector_covector_pair B hγ) ?_ ?_
  · rw [hV]; exact bilinear_form_nonneg_add (h _).1 (h _).1
  · rw [hV']; exact bilinear_form_nonneg_add (h _).2 (h _).2

theorem AlgebraicCoordinateData.elimination_of_distinct_indices (h : AlgebraicCoordinateData B γ y) (hst : t ≠ s) : HomogeneousEliminationData (polynomial_expression_bound_map_of_monomials B γ s) (hyp B γ t) y :=
  elimination_data_of_nonneg (NormalizedActionData.adj_100 B hγ (projective_point_condition_2 t) (projective_functional_ne_zero_1 hst)) (h s).1 (h t).2

theorem AlgebraicCoordinateData.change_modulus_compatibility (h : AlgebraicCoordinateData B γ y) (hst : s ≠ t) : Mri_100.weighted_witt_matrix_condition (change_box_modulus B γ s) (change_box_modulus B γ t) y :=
  (compatible_pair_change_modulus B hγ hst).weighted_condition_iff_elimination.2
    (elimination_data_of_nonneg (compatible_pair_change_modulus B hγ hst) (bilinear_form_change_modulus_nonneg h s) (bilinear_form_change_modulus_nonneg h t))

open Classical in
theorem measure_structure_of_indicator {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    CompatibleProjectiveFiltrations p fun v => change_box_modulus B γ (Function.invFun (exists_intermediate_field_with_indep_generators p) v) := by
  refine ⟨fun s s' h => by simpa only [inv_fun_apply_projective_lift] using compatible_pair_change_modulus B hγ h, fun s => ?_⟩
  have hT : ({((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), OnePoint.infty} :
      Finset (OnePoint (padic_matrix_set_transform p))) = Finset.map (exists_intermediate_field_with_indep_generators p)
        {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
          OnePoint.infty} := by
    simp [exists_intermediate_field_with_indep_generators]
  have h3 := EquivariantVectorCovectorFamily.equivariant_pair_condition.prime_power_modulus_comparison B.mass (B.B.indicator_weight_condition I ⟨γ, hγ⟩ fun μ => congrFun hI μ) _
    (Finset.card_eq_three.2 ⟨_, _, _, by simp, OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 1,
      rfl⟩) s
  rw [hT, inv_fun_apply_projective_lift, affine_equation_factorization B hγ, ← h3]
  simp only [affine_equation_factorization B hγ]
  exact measure_hom_of_singleton_bounds p _ _ _ B.φ (B.eta_100 Unit)

theorem AlgebraicCoordinateData.frame_representative_modulus_identity (h : AlgebraicCoordinateData B γ y) : filtration_family_condition (fun v => change_box_modulus B γ (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) y := by
  have hei_103 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
    fun e => zero_ne_one (OnePoint.coe_injective e)
  simp only [filtration_family_condition, ← cartier_image_zero, ← exists_fixed_frame_representative, ← exists_invariant_frame_representative, inv_fun_apply_projective_lift]
  exact ⟨h.change_modulus_compatibility hγ hei_103, h.change_modulus_compatibility hγ (OnePoint.coe_ne_infty 0),
    h.change_modulus_compatibility hγ (OnePoint.coe_ne_infty 1)⟩

omit hγ in
theorem add_smul_right_comm {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hy : HomogeneousEliminationData n n' y) (hy' : HomogeneousEliminationData n n' y')
    (c : ℝ≥0) : y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [binary_sum_comm y y', HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 hn c) (hy'.bilinear_rat_smul_left c) (hy.bilinear_rat_smul_left c), binary_sum_comm y']

theorem real_place_factor_translate_1 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (N : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, AlgebraicCoordinateData B γ (y v))
    (s) : real_place_factor p N (fun v => ω • polynomial_expression_bound_map_of_monomials B γ v ⊞₂ y v) s =
      ((N.card * ω - projective_set_weight N ω) / 2) • V B γ ⊞₂ projective_set_weight N ω • polynomial_expression_bound_map_of_monomials B γ (exists_scaled_comparison_maps N ω s) ⊞₂ real_place_factor p N y s := by
  have adj_100 := compatible_vector_covector_pair B hγ
  have local_property_of_uniform_presentations := fun v => (homogeneous_elimination_transforms B hγ hγ v).1
  have rational_function_derivation_identity : ∀ v ∈ N, ω • polynomial_expression_bound_map_of_monomials B γ v ⊞₂ y v = (ω • change_box_modulus B γ v ⊞₂ y v) ⊞₂ (ω * (1 / 2)) • V B γ :=
    fun v wed_100 => by
      rw [← (change_box_add_half B hγ v).1, smul_metric_cone_box, smul_smul]
      exact add_smul_right_comm adj_100 ((local_property_of_uniform_presentations v).smul ω) ((hy v wed_100).homogeneous_elimination_transforms hγ) _
  have rat_func_derivation_identity : real_place_factor p N (fun v => ω • change_box_modulus B γ v ⊞₂ y v) s =
      projective_set_weight N ω • change_box_modulus B γ (exists_scaled_comparison_maps N ω s) ⊞₂ real_place_factor p N y s := by
    have := projective_filtration_weight_bound p (pairing_singleton_eq_integral B) (measure_structure_of_indicator hγ hI) N
      (fun v => y (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
      (fun v wed_100 => by rw [inv_fun_apply_projective_lift]; exact (hy v wed_100).frame_representative_modulus_identity hγ) (fun _ => ω) (fun _ => ω)
      (fun _ _ => rfl) s
    rwa [inv_fun_apply_projective_lift] at this
  have hd : projective_set_weight N ω ≤ N.card * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using projective_weight_sum_le_sum_1 N (fun _ => ω)
  have hk : projective_set_weight N ω * (1 / 2) + (N.card * ω - projective_set_weight N ω) / 2 = N.card * (ω * (1 / 2)) := by
    apply NNReal.eq; push_cast [NNReal.coe_sub hd]; ring
  rw [real_place_factor_congr_1 N s rational_function_derivation_identity,
    real_place_factor_translate N s adj_100 (fun v wed_100 => HomogeneousEliminationData.box adj_100 ((local_property_of_uniform_presentations v).smul ω) ((hy v wed_100).homogeneous_elimination_transforms hγ)), rat_func_derivation_identity,
    ← (change_box_add_half B hγ _).1, smul_metric_cone_box, smul_smul, binary_sum_comm _ (_ • change_box_modulus B γ _ ⊞₂ _),
    (((local_property_of_uniform_presentations _).smul _).opposite_translations_cancel adj_100 _ _).1, hk,
    add_smul_right_comm adj_100 ((local_property_of_uniform_presentations _).smul _) (homogeneous_elimination_real_place N s adj_100 fun v wed_100 => (hy v wed_100).homogeneous_elimination_transforms hγ)]

end Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
