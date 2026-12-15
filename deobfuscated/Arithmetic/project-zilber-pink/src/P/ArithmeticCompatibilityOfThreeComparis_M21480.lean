import P.ArithmeticCompatibility_M34877
import P.TendstoOfFlatValuationTransfer_M97952
import P.TrdegOfIndependentCoordinatePolynomial_M64878
import P.EvalSumElimEqAlgebraMapMul_M24192
import P.ExistsCoordinateSliceDegreeLtThree_M21636
import P.EventuallyAndOfFieldExtensions_M32523
import P.ExistsIntegralCommutatorExpansion_M92669

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.analytic_polynomial_bound_3
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.S ArithmeticMatrix.ProjectiveVarieties_1
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation Lie complex_of_rooted_direction_system exi_130)
open is_admissible_matrix (sum_root_multiplicity_eq_degree polynomial_sum_bound theta_coordinate_value_pow_four_transform exists_nonzero_twisted_power_sum rational_span)
open Sym_100.B (real_linear_combination residue_subspace_element coordinate_map_eq_sum residue_element_eq_sum eq_of_coordinates coordinate_operators_commute)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}

def lie_comparison_of_root_relations {R : Type} [Zero R] (A : upper_half_plane_relation (g + r) R) (C : upper_half_plane_relation g' R) : upper_half_plane_relation (g + g' + (r + 0)) R := sum_root_multiplicity_eq_degree (g := g') (r := 0) (g₁ := g) (r₁ := r) A C
section
variable {R : Type} [Field R] (A A' : upper_half_plane_relation (g + r) R) (C C' : upper_half_plane_relation g' R)
theorem lie_component_add : lie_comparison_of_root_relations A C + lie_comparison_of_root_relations A' C' = lie_comparison_of_root_relations (A + A') (C + C') := is_admissible_matrix.small_range_lie_subspace_laws.pair_map_add (g := g') (r := 0) A A' C C'
theorem lie_component_sub : lie_comparison_of_root_relations A C - lie_comparison_of_root_relations A' C' = lie_comparison_of_root_relations (A - A') (C - C') := is_admissible_matrix.small_range_lie_subspace_laws.block_matrix_sub (g := g') (r := 0) A A' C C'
theorem lie_comparison_smul (t : R) : t • lie_comparison_of_root_relations A C = lie_comparison_of_root_relations (t • A) (t • C) := is_admissible_matrix.small_range_lie_subspace_laws.smul_block_matrix (g := g') (r := 0) A C t
theorem block_diagonal_mul_1 : lie_comparison_of_root_relations A C * lie_comparison_of_root_relations A' C' = lie_comparison_of_root_relations (A * A') (C * C') := is_admissible_matrix.LT.ComplexMatrices.block_sum_mul (g := g') (r := 0) A A' C C'
theorem map_mem_differential_space {S : Type} [Zero S] (f : R → S) (h : f 0 = 0) : (lie_comparison_of_root_relations A C).map f = lie_comparison_of_root_relations (A.map f) (C.map f) :=
  is_admissible_matrix.LT.ComplexMatrices.map_block_matrix (g := g') (r := 0) f h A C
variable {A A' C C'}
theorem block_comparison_injective (h : lie_comparison_of_root_relations A C = lie_comparison_of_root_relations A' C') : A = A' ∧ C = C' := is_admissible_matrix.small_range_lie_subspace_laws.paired_data_injective (g := g') (r := 0) h
end
theorem mem_det_transform_zero_iff {σ : WittCoordinateLift g'} : σ ∈ theta_coordinate_value_pow_four_transform g' 0 ↔ σ ∈ exi_130 g' := ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem valuation_predicate_eq_power_sum (a : EmbeddingWeightHypotheses) {σ : WittCoordinateLift g'} (h : σ ∈ exi_130 g') : is_admissible_matrix.transfer_invariant_valuation_predicate (g := g') (r := 0) σ = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system σ) := by
  have := congrArg is_admissible_matrix.algebraic_descent_of_valuation_tests (a.l.analytic_matrix_condition_20 g' 0 σ (mem_det_transform_zero_iff.2 h)).2.2.1
  rw [((a.l.scalar_field_condition g' 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1] at this
  refine Eq.trans ?_ this
  ext (i | i) (j | j) <;> rfl
theorem bottom_doubled_le_lie (𝔥 : Lie (g + r)) : is_admissible_matrix.bounded_doubled_coordinates g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨_, rfl, rfl⟩
  simpa using 𝔥.zero_mem)
theorem exists_rescaled_parameter_bounds {k : ℕ} {x : complex_coordinate_condition k ℝ} {A : Matrix (Fin k) (Fin n) ℂ} : block_mem_lie_algebra_iff ((2 : ℝ) • x) = A *ᵥ ((2 * I) • μ) ↔ block_mem_lie_algebra_iff x = A *ᵥ (I • μ) := by
  rw [mul_smul, mulVec_smul, show block_mem_lie_algebra_iff ((2 : ℝ) • x) = (2 : ℂ) • block_mem_lie_algebra_iff x from funext fun i => by simp [block_mem_lie_algebra_iff]]
  exact (smul_right_injective _ two_ne_zero).eq_iff

variable (e : TaggedMatrixPreservation D μ₀ r B 𝔲) (c : Sym_100.SeparatingFormFamily B.D.L B.D.y₀ g' m)
theorem residue_subspace_decomposition (x : complex_coordinate_condition B.D.n ℝ) : exists_nonzero_twisted_power_sum (c.mul_vec_mem_ideal x) = real_linear_combination ℂ c (block_mem_lie_algebra_iff ((2 : ℝ) • x)) + residue_subspace_element ℂ c (block_mem_lie_algebra_iff c.t) := by
  rw [Sym_100.B.translation_cocycle_identity, ← map_smul]
  generalize (2 : ℝ) • x = y
  ext; simp [exists_nonzero_twisted_power_sum, coordinate_map_eq_sum, residue_element_eq_sum, Matrix.sum_apply, block_mem_lie_algebra_iff]
theorem map_re_line_add_residue (x w) : (real_linear_combination ℂ c x + residue_subspace_element ℂ c w).map re = real_linear_combination ℝ c (re ∘ x) + residue_subspace_element ℝ c (re ∘ w) := by
  ext; simp [coordinate_map_eq_sum, residue_element_eq_sum, Matrix.sum_apply]
theorem map_linear_line_add_residue (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (real_linear_combination ℂ c x + residue_subspace_element ℂ c w).map φ = real_linear_combination ℚ c (φ ∘ x) + residue_subspace_element ℚ c (φ ∘ w) := by
  ext; simp [coordinate_map_eq_sum, residue_element_eq_sum, Matrix.sum_apply, mul_comm (x _), mul_comm (w _), ← Rat.smul_def, mul_comm (φ _)]
def arithmetic_compatibility_of_three_comparisons (R : Type) [Field R] : (complex_coordinate_condition n R × complex_coordinate_condition m R) →ₗ[R] upper_half_plane_relation (g + g' + (r + 0)) R where
  toFun p := lie_comparison_of_root_relations (ex R e.ρ p.1) (real_linear_combination R c (minpoly_eq_of_monic_irreducible R e.α *ᵥ p.1) + residue_subspace_element R c p.2)
  map_add' p q := by
    simp only [lie_component_add, Prod.fst_add, Prod.snd_add, map_add, mulVec_add]
    exact congrArg _ (add_add_add_comm ..)
  map_smul' t p := by simp only [lie_comparison_smul, Prod.smul_fst, Prod.smul_snd, map_smul, mulVec_smul, smul_add, RingHom.id_apply]
theorem valuation_bound_apply_pair (x w) : arithmetic_compatibility_of_three_comparisons e c ℚ (x, w) = lie_comparison_of_root_relations (e.ρ x) (real_linear_combination ℚ c (e.α *ᵥ x) + residue_subspace_element ℚ c w) := congrArg (lie_comparison_of_root_relations · _) (map_extended_matrix e.ρ LinearMap.id x)
theorem map_comparison_matrix (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (arithmetic_compatibility_of_three_comparisons e c ℂ (x, w)).map φ = arithmetic_compatibility_of_three_comparisons e c ℚ (φ ∘ x, φ ∘ w) := by
  rw [valuation_bound_apply_pair, ← map_extended_matrix, ← map_sum_mul_of_mem_subfield, ← map_linear_line_add_residue]; exact map_mem_differential_space _ _ _ φ.map_zero
theorem bracket_pair_eq_ad (x w y v) : ⁅arithmetic_compatibility_of_three_comparisons e c ℚ (x, w), arithmetic_compatibility_of_three_comparisons e c ℚ (y, v)⁆ = arithmetic_compatibility_of_three_comparisons e c ℚ (ad D.L ℚ x *ᵥ y, 0) := by
  rw [Ring.lie_def, valuation_bound_apply_pair, valuation_bound_apply_pair, valuation_bound_apply_pair, block_diagonal_mul_1, block_diagonal_mul_1, lie_component_sub, Sym_100.B.mul_add_residue_expansion, (e.exists_integral_commutator_expansion x).2.2, complex_embedding_intertwines_ad, map_zero, add_zero (real_linear_combination ℚ c _)]
theorem fst_eq_of_pair_image_eq {x w y v} (h : arithmetic_compatibility_of_three_comparisons e c ℚ (x, w) = arithmetic_compatibility_of_three_comparisons e c ℚ (y, v)) : x = y := by
  rw [valuation_bound_apply_pair, valuation_bound_apply_pair] at h
  exact inj e (block_comparison_injective h).1 (eq_of_coordinates c B.D.mem (coordinate_operators_commute c w) (coordinate_operators_commute c v) (block_comparison_injective h).2)
def AbelianUniformizationData_1 (D : ApproximateRootTranslations n) (U : RootCorootAxioms n) : Prop := ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem finite_count_bound_holds : AbelianUniformizationData_1 D ⊤ := fun _ _ _ _ => trivial
theorem exists_small_nonzero_ideal_element_1 : AbelianUniformizationData_1 D ⊥ := by rintro _ - _ rfl; exact mulVec_zero _
variable {U : RootCorootAxioms n} (u : AbelianUniformizationData_1 D U)
def hU_1 : Lie (g + g' + (r + 0)) := { (U.prod ⊤).map (arithmetic_compatibility_of_three_comparisons e c ℚ) with
  lie_mem' := by
    rintro _ _ ⟨p, a, rfl⟩ ⟨q, b, rfl⟩
    exact ⟨(_, 0), ⟨u _ a.1 _ b.1, trivial⟩, (bracket_pair_eq_ad e c p.1 p.2 q.1 q.2).symm⟩ }
theorem mem_chart_subspace_iff {A} : A ∈ hU_1 e c u ↔ ∃ x ∈ U, ∃ w, arithmetic_compatibility_of_three_comparisons e c ℚ (x, w) = A :=
  ⟨fun ⟨p, a, h⟩ => ⟨p.1, a.1, p.2, h⟩, fun ⟨x, a, w, h⟩ => ⟨(x, w), ⟨a, trivial⟩, h⟩⟩
theorem valuation_test_iff_mem_span {x w} : arithmetic_compatibility_of_three_comparisons e c ℂ (x, w) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (hU_1 e c u) ↔ x ∈ rational_span ℂ (U : Set (complex_coordinate_condition n ℚ)) := by
  rw [is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds, vanishing_of_many_curve_points_2.mem_rational_span_iff]
  refine forall_congr' fun φ => ?_
  rw [map_comparison_matrix, mem_chart_subspace_iff]
  exact ⟨fun ⟨y, a, v, h⟩ => fst_eq_of_pair_image_eq e c h ▸ a, fun a => ⟨_, a, _, rfl⟩⟩
theorem linear_map_mem_of_span : is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (hU_1 e c u) ≤ LinearMap.range (arithmetic_compatibility_of_three_comparisons e c ℂ) := Submodule.span_le.2 (by
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
  refine ⟨(derivation_valuation_bound_mono ℂ p.1, derivation_valuation_bound_mono ℂ p.2), eq_of_rat_linear_forms fun φ => ?_⟩
  have k : ∀ {N} (x : complex_coordinate_condition N ℚ), φ ∘ derivation_valuation_bound_mono ℂ x = φ 1 • x := fun x => funext fun i =>
    (congrArg φ (Rat.smul_one_eq_cast ℂ _).symm).trans ((φ.map_smul _ _).trans (mul_comm _ _))
  rw [map_comparison_matrix, k, k, ← Prod.smul_mk, map_smul, ← map_smul_rat_matrix, one_smul]; rfl)
variable (a : EmbeddingWeightHypotheses)
include a
theorem exists_bounded_integral_realization : ∀ A ∈ hU_1 e c u, is_admissible_matrix.rational_block_condition A := fun A h => by
  obtain ⟨x, -, w, rfl⟩ := (mem_chart_subspace_iff e c u).1 h
  obtain ⟨s, t, k⟩ := (e.exists_integral_commutator_expansion x).1
  rw [valuation_bound_apply_pair]
  exact ⟨(is_admissible_matrix.small_range_lie_subspace_laws.place_specialization_sum_iff (g := g') (r := 0)).2 ⟨s, Sym_100.B.bounded_adjoin_generator_1 c a.G.f.exponential_coordinates_2 _ ((Sym_100.B.residue_linear_combination_add c _).2 ⟨_, _, rfl⟩)⟩, t,
    (is_admissible_matrix.small_range_lie_subspace_laws.block_eigenvector_condition_iff (g := g') (r := 0) t).2 ⟨k, fun j => j.elim0⟩⟩
variable {c} {τ : complex_coordinate_condition B.D.n ℝ → WittCoordinateLift g'} (affine_lie_morphism_of_torsion_fixed : PolynomialMethods.B.AffineLieMorphism c τ)
include affine_lie_morphism_of_torsion_fixed
theorem complex_chart_weight_formula (h : μ ∈ prime_quotient_substitution_relations D μ₀) : exists_combined_theta_data e τ μ ∈ theta_coordinate_value_pow_four_transform (g + g') (r + 0) ∧ is_admissible_matrix.transfer_invariant_valuation_predicate (exists_combined_theta_data e τ μ) = arithmetic_compatibility_of_three_comparisons e c ℂ ((2 * I) • μ, block_mem_lie_algebra_iff c.t) := by
  obtain ⟨x, p, q⟩ := derivation_tower_empty_tail e h
  obtain ⟨k, -, k'⟩ := (a.l.analytic_continuity_1 g r g' 0).1 (e.σ μ).1 (τ (e.σ μ).2)
  have o := affine_lie_morphism_of_torsion_fixed _ x.2
  have s := k.2 ⟨x.1, mem_det_transform_zero_iff.2 o.1.1⟩
  refine ⟨s, (k' s).trans ?_⟩
  rw [valuation_predicate_eq_power_sum a o.1.1, o.2, residue_subspace_decomposition, exists_rescaled_parameter_bounds.2 p, q]; rfl
theorem valuation_bound_of_canonical_data (h : μ ∈ prime_quotient_substitution_relations D μ₀) : is_admissible_matrix.SmallRangeSequence (hU_1 e c u) (exists_combined_theta_data e τ μ) ↔ μ ∈ rational_span ℂ (U : Set (complex_coordinate_condition n ℚ)) := by
  obtain ⟨p, q⟩ := complex_chart_weight_formula e a affine_lie_morphism_of_torsion_fixed h
  rw [is_admissible_matrix.SmallRangeSequence, and_iff_right p, and_iff_right (exists_bounded_integral_realization e c u a), q, valuation_test_iff_mem_span, Submodule.smul_mem_iff _ (by simp)]
variable (pt : Sym_100.etale_solution_specialization_lift)
include pt
theorem exists_theta_mem_mul_with_smul_identity {T} (h : is_admissible_matrix.SmallRangeSequence (hU_1 e c u) T) : T ∈ exists_combined_theta_data e τ '' prime_quotient_substitution_relations D μ₀ := by
  obtain ⟨⟨ν, w⟩, k⟩ := linear_map_mem_of_span e c u h.2.2
  obtain ⟨μ, rfl⟩ : ∃ μ, (2 * I) • μ = ν := ⟨(2 * I)⁻¹ • ν, smul_inv_smul₀ (by simp) _⟩
  obtain ⟨s, σ, rfl⟩ := is_admissible_matrix.small_range_lie_subspace_laws.eval_sum_elim_eq_algebra_map_mul (g := g') (r := 0) a.l.analytic_matrix_condition_20 h.1 k.symm
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := (a.l.analytic_continuity_1 g r g' 0).1 s σ
  obtain ⟨m1, dot_product_singleton_words⟩ := shifted_commutator_sandwich_eq_zero.1 h.1
  obtain ⟨p, q⟩ := block_comparison_injective (k.trans (mul_106 h.1))
  replace q := q.trans (valuation_predicate_eq_power_sum a dot_product_singleton_words.2)
  obtain ⟨x, hx, o⟩ := pt g' _ m _ _ c B.D.mem σ ((is_admissible_matrix.subfield_descent.U.period_mem_substitution_relations a.G.f.coefficient_norm_1).2 ⟨dot_product_singleton_words.2, (Sym_100.B.mem_real_span_of_rational_duals c _).2
    ⟨_, _, (congrArg (Matrix.map · re) q).symm.trans (map_re_line_add_residue c _ _)⟩⟩)
  have z := (comparison_matrices_inverse e (μ := μ) (x := (s, x))).2 ⟨⟨m1, hx⟩, exists_rescaled_parameter_bounds.1 (eq_of_coordinates c B.D.mem (coordinate_operators_commute c _) (coordinate_operators_commute c _)
    (q.trans ((congrArg exists_nonzero_twisted_power_sum o.2).trans (residue_subspace_decomposition c x)))).symm, p.symm⟩
  refine ⟨μ, z.1, ?_⟩
  rw [exists_combined_theta_data, ← z.2]
  exact congrArg (polynomial_sum_bound (g := g') (r := 0) s) ((a.G.f.coefficient_norm_1 g').2.1 (affine_lie_morphism_of_torsion_fixed x hx).1.1 dot_product_singleton_words.2 ((affine_lie_morphism_of_torsion_fixed x hx).2.trans o.2.symm))
theorem prime_degree_bounds_map_cast_int_matrix (h : μ ∈ exists_uniform_specialization_bounds D μ₀ U) : is_admissible_matrix.SmallRangeSequence (hU_1 e c u) (exists_combined_theta_data e τ μ) ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (hU_1 e c u) (exists_combined_theta_data e τ μ) = exists_combined_theta_data e τ '' exists_uniform_specialization_bounds D μ₀ U := by
  have k := (valuation_bound_of_canonical_data e u a affine_lie_morphism_of_torsion_fixed h.1).2 h.2
  refine ⟨k, Set.ext fun T => k.mem_auxiliary_sequence_of_small_range.trans ⟨fun t => ?_, ?_⟩⟩
  · obtain ⟨ν, p, rfl⟩ := exists_theta_mem_mul_with_smul_identity e u a affine_lie_morphism_of_torsion_fixed pt t
    exact ⟨ν, ⟨p, (valuation_bound_of_canonical_data e u a affine_lie_morphism_of_torsion_fixed p).1 t⟩, rfl⟩
  · rintro ⟨ν, p, rfl⟩
    exact (valuation_bound_of_canonical_data e u a affine_lie_morphism_of_torsion_fixed p.1).2 p.2
theorem top (h : μ ∈ prime_quotient_substitution_relations D μ₀) : is_admissible_matrix.SmallRangeSequence (hU_1 e c finite_count_bound_holds) (exists_combined_theta_data e τ μ) ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (hU_1 e c finite_count_bound_holds) (exists_combined_theta_data e τ μ) = exists_combined_theta_data e τ '' prime_quotient_substitution_relations D μ₀ := by
  have k : exists_uniform_specialization_bounds D μ₀ ⊤ = prime_quotient_substitution_relations D μ₀ := Set.ext fun _ => and_iff_left (vanishing_of_many_curve_points_2.mem_rational_span_iff.2 fun _ => trivial)
  exact k ▸ prime_degree_bounds_map_cast_int_matrix e finite_count_bound_holds a affine_lie_morphism_of_torsion_fixed pt (k.ge h)
theorem adjoin_generator_comparison {𝔩 T} (h : is_admissible_matrix.SmallRangeSequence 𝔩 T) (s : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ exists_combined_theta_data e τ '' prime_quotient_substitution_relations D μ₀) :
    ∃ U, AbelianUniformizationData_1 D U ∧ (exists_uniform_specialization_bounds D μ₀ U).Nonempty ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T = exists_combined_theta_data e τ '' exists_uniform_specialization_bounds D μ₀ U := by
  obtain ⟨U, hU'⟩ : ∃ U : RootCorootAxioms n, ∀ x, x ∈ U ↔ ∃ w, arithmetic_compatibility_of_three_comparisons e c ℚ (x, w) ∈ 𝔩 := ⟨(𝔩.toSubmodule.comap (arithmetic_compatibility_of_three_comparisons e c ℚ)).map (LinearMap.fst _ _ _),
    fun x => ⟨by rintro ⟨p, k, rfl⟩; exact ⟨p.2, k⟩, fun ⟨w, k⟩ => ⟨(x, w), k, rfl⟩⟩⟩
  have u : AbelianUniformizationData_1 D U := fun x p y q => let ⟨w, p⟩ := (hU' x).1 p; let ⟨v, q⟩ := (hU' y).1 q
    (hU' _).2 ⟨0, bracket_pair_eq_ad e c x w y v ▸ 𝔩.lie_mem p q⟩
  have s' : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ exists_combined_theta_data e τ '' exists_uniform_specialization_bounds D μ₀ U := fun T' t => by
    obtain ⟨ν, p, rfl⟩ := s t
    have := (h.mem_auxiliary_sequence_of_small_range.1 t).2.2
    rw [(complex_chart_weight_formula e a affine_lie_morphism_of_torsion_fixed p).2, is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds] at this
    exact ⟨ν, ⟨p, (Submodule.smul_mem_iff _ (show 2 * I ≠ 0 by simp)).1 (vanishing_of_many_curve_points_2.mem_rational_span_iff.2 fun φ => (hU' _).2 ⟨_, map_comparison_matrix e c φ _ _ ▸ this φ⟩)⟩, rfl⟩
  obtain ⟨μ, p, rfl⟩ := s' (is_admissible_matrix.mem_analytic_sequence_of_transform 𝔩 h.1)
  refine ⟨U, u, ⟨μ, p⟩, s'.antisymm ?_⟩
  obtain ⟨t1, t2⟩ := top e a affine_lie_morphism_of_torsion_fixed pt p.1
  obtain ⟨-, mt, galois_valuation_estimate, nz, -, un⟩ := (a.l.module_condition_1 _ _).2.2 _ h.1
  obtain ⟨-, u1, mem_subfield_of_algebraic_sequence, -⟩ := un ⊥ (by rintro _ rfl; exact isSymm_zero)
  have h_le_1824 := fun 𝔩 h => (a.l.analytic_continuity_2 (g + g') (r + 0) 𝔩 (exists_combined_theta_data e τ μ) h).2.2.2.1
  have ce : ∀ A ∈ hU_1 e c finite_count_bound_holds, ∀ Z ∈ hU_1 e c exists_small_nonzero_ideal_element_1, ⁅A, Z⁆ = 0 := fun A p Z q => by
    obtain ⟨x, -, w, rfl⟩ := (mem_chart_subspace_iff e c _).1 p
    obtain ⟨_, rfl, v, rfl⟩ := (mem_chart_subspace_iff e c _).1 q
    rw [bracket_pair_eq_ad, mulVec_zero]; exact map_zero _
  have map_zeta_ratio_inv_action := (nz _ (exists_bounded_integral_realization e c exists_small_nonzero_ideal_element_1 a)).2 ((mt _ t1.2.2).trans fun A p =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun Z q => ce A p Z q ▸ zero_mem _)
  have determinant_product_equations_of_fintype := ((h_le_1824 _ map_zeta_ratio_inv_action _ u1).2.2.2.1.1 fun T t => by
    obtain ⟨ν, q, rfl⟩ := t2.le (is_admissible_matrix.auxiliary_set_mono (show hU_1 e c exists_small_nonzero_ideal_element_1 ≤ hU_1 e c finite_count_bound_holds from fun _ ⟨p, _, k⟩ => ⟨p, ⟨trivial, trivial⟩, k⟩) _ t)
    have := t.2
    rw [(complex_chart_weight_formula e a affine_lie_morphism_of_torsion_fixed q).2, (complex_chart_weight_formula e a affine_lie_morphism_of_torsion_fixed p.1).2, ← map_sub, Prod.mk_sub_mk, valuation_test_iff_mem_span, ← smul_sub, Submodule.smul_mem_iff _ (by simp),
      vanishing_of_many_curve_points_2.mem_rational_span_iff] at this
    rw [sub_eq_zero.1 (eq_zero_of_dual_vanishes this)]
    exact is_admissible_matrix.mem_analytic_sequence_of_transform _ h.1).trans ((is_admissible_matrix.dyadic_bound_mono inf_le_right _).trans mem_subfield_of_algebraic_sequence.le)
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := (h_le_1824 _ (h_le_1824 _ (galois_valuation_estimate _ h).1 _ (galois_valuation_estimate _ t1).1).1 _ map_zeta_ratio_inv_action).2.2.2.2 fun Z q => (LieSubalgebra.mem_normalizer_iff _ _).2 fun A p => by
    rw [← lie_skew, ce A p.2 Z q, neg_zero]; exact zero_mem _
  rw [finrank_bot] at determinant_product_equations_of_fintype
  rw [← (prime_degree_bounds_map_cast_int_matrix e u a affine_lie_morphism_of_torsion_fixed pt p).2]
  refine (is_admissible_matrix.auxiliary_set_mono (fun A k => ?_) _).trans ((h_le_1824 _ mixed_anticommutator_eq_scaled_delta _ (galois_valuation_estimate _ h).1).2.2.2.1.2
    (le_trans (by omega) (is_admissible_matrix.dyadic_bound_mono (le_inf le_sup_left inf_le_left) _)))
  obtain ⟨x, k', w, rfl⟩ := (mem_chart_subspace_iff e c u).1 k
  obtain ⟨v, k⟩ := (hU' x).1 k'
  rw [show (x, w) = (x, v) + (0, w - v) by simp, map_add]
  exact add_mem ((le_sup_left : _ ≤ _ ⊔ hU_1 e c exists_small_nonzero_ideal_element_1) ⟨k, _, ⟨trivial, trivial⟩, rfl⟩)
    ((le_sup_right : _ ≤ (𝔩 ⊓ hU_1 e c finite_count_bound_holds) ⊔ _) ⟨(0, _), ⟨rfl, trivial⟩, rfl⟩)
end ArithmeticAlgebra.analytic_polynomial_bound_3
