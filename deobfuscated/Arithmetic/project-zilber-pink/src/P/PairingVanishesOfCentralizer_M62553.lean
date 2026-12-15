import P.ScaledFromColsWeightLe_M34315
import P.ScaledObservablePreservesInvariantTens_M68622
import P.MinimalRelationOfIndependentEval_M20089
import P.LevelPresentationCriterion_M90940
import P.TrdegOfIndependentCoordinatePolynomial_M75445
import P.ExistsMonicDivisionDegreeBound_M25418
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.RationalMatrixExtensionMul_M57920
import P.ExistsColumnChoiceForDetProduct_M52969

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.W.AnalyticMap
open Matrix finite_scale_index finite_scale_index.polynomial_differentiation_condition_1 PolynomialMethods.weighted_residue_bound
open finite_scale_index.W (isi_100 bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds ThetaLevelHypotheses valuative_differential_condition bounded_presentation_embedding matrix_sequence_congruence)
open PolynomialMethods.K (coordinate_row_pairing ScaleDominates o097893)

def centralizer_matrix_submodule_condition : Prop := ∀ (D₀ : IsHypersurfacePresentation) y₀ (s : transform_compatible D₀.n ℚ) P₀ n R, HeightGrowthBounds D₀ R → n ≤ R → dependent_automorphy_entries ℝ R y₀ → IteratedIdealBounds R s → valuative_differential_condition D₀ → y₀ ∈ D₀.X →
  (∀ ω ∈ matrix_sequence_congruence D₀, ω * s = s * ω) → OrthogonalIdempotentDecomposition D₀ P₀ → (∀ W : Submodule ℝ (complex_coordinate_condition D₀.n ℝ), (∀ x ∈ W, P₀ *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D₀.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₀.pp y₀, bifiltration_and_deriv_compatibility_of_over s *ᵥ v = v → ad D₀.L ℝ v *ᵥ x ∈ W) → W = ⊥) → ∀ (D : IsHypersurfacePresentation) ι (Y : ℕ) (t : transform_compatible D.n ℚ), valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι Y Y →
  t * ι = ι * s → (∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω) → ∀ l α, N.ProductFieldAutomorphism D α → l * α = α * bifiltration_and_deriv_compatibility_of_over t → PositiveTraceInvolution D l (α *ᵥ aeval_eq_zero_iff_of_prime_relation ι y₀) → ∀ (Z k : ℕ) f, 0 < k → D.DifferentiablePointGerm f →
  (∀ x ∈ ThetaLevelHypotheses D l, isi_100 D k f x ≤ 1) → ∀ x ∈ ThetaLevelHypotheses D l, WronskianValuationBounds D Z x →
    ∃ x' ∈ ThetaLevelHypotheses D l, WronskianValuationBounds D ((Y + 2) ^ A 892 R) x' ∧ isi_100 D k f x ≤ (Y + Z + 2) ^ (A 892 R * k) * isi_100 D k f x'

theorem pairing_vanishes_of_centralizer (nd : weighted_residue_bound.polynomial_witness_bound) (not_countable_image_ball : weighted_residue_bound.ideal_variable_locus) (pow_100 : SiegelGeometry.N.reduced_period_matrix_criterion) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) : centralizer_matrix_submodule_condition := by
  intro D₀ y₀ s P₀ n R h l ay sq s₀ m c i w D ι Y t s₁ l' eval_eq_zero_of_aeval_eq_zero_of_indep e c' u α a e' v Z k f
  have b := h.1
  have : ScaleDominates (coordinate_row_pairing b) D.n 0 := ⟨l'.trans l⟩
  obtain ⟨P₁, i₁, r₁⟩ := ValuedPolynomialEvaluation.minimal_relation_of_independent_eval (F := A 9) ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩ D₀ y₀ (bifiltration_and_deriv_compatibility_of_over s) P₀ R b ⟨h.2.1.1, fun i j k => by
    simpa [ad, Pi.single_apply] using h.2.1.2 i j k⟩ ay (fun j => K.P.dependent_map (Rat.castHom ℝ) (sq j.1 j.2.1)) m i w
  rw [show mem_succ_of_bounded_iteration (A 9) R = A 891 R from (congrFun (Function.iterate_mul (ack 6) 9 99) R).symm] at r₁
  obtain ⟨P₂, i₂, r₂⟩ := PolynomialMatrix.uniform_points_polynomial_condition_1 D₀ D ι Y Y _ y₀ s t P₁ s₀ s₁ eval_eq_zero_of_aeval_eq_zero_of_indep m e c c' i₁ r₁
  obtain ⟨i₃, r₃⟩ := PolynomialMatrix.differential_measure_condition_17 D _ _ _ u P₂ α a e' i₂ r₂
  have dt := eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1
  exact nd D _ u _ (A 891 R) _ _ Y Z k (scaled_observable_family D.n) f (not_countable_image_ball _ _ (o097893 (coordinate_row_pairing b) _ 891)) (Nat.cast_le.2 (by
    unfold scaled_observable_family SiegelGeometry.N.dist_le_of_rare_residue_error; exact o097893 (coordinate_row_pairing b) _ 891)) (scaled_observable_preserves_invariant_tensors pow_100 exists_square_decomposition_of_quartic _) (o097893 (coordinate_row_pairing b) _ 891) (exists_finite_level_transforms _ D Y le_rfl s₁ dt) s₁ dt v i₃ r₃
    ((box_size_le_of_four_mul_le (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by omega))).trans_eq (congrArg _ NumberFieldPolynomials_5.iterate_bound_add))

theorem extension_one {n : ℕ} : bifiltration_and_deriv_compatibility_of_over (1 : transform_compatible n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
variable (h : centralizer_matrix_submodule_condition) {D₀ : IsHypersurfacePresentation} {n R : ℕ} (a : HeightGrowthBounds D₀ R) (l : n ≤ R)
include h a l
theorem exists_scaled_difference (s₀ : valuative_differential_condition D₀) (D : IsHypersurfacePresentation) (ι) (X Z k : ℕ) (f) (s : valuative_differential_condition D) (l' : D.n ≤ n) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding D₀ D ι X X) (com_109 : 0 < k) (m : f ∈ D.affine_pullback_mem)
    (b : ∀ y ∈ D.X, isi_100 D k f y ≤ 1) (x) (t : WronskianValuationBounds D Z x) :
    ∃ y, WronskianValuationBounds D ((X + 2) ^ A 892 R) y ∧ isi_100 D k f x ≤ (X + Z + 2) ^ (A 892 R * k) * isi_100 D k f y := by
  have frame_residual : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have weighted_projectors_mul_inverse : N.ProductFieldAutomorphism D (1 : transform_compatible D.n ℝ) := ⟨by simp, by simp⟩
  refine (h D₀ D₀.y₀ 1 1 n R a l a.2.2 (fun i j => FiniteVariableFamily.exists_bounded_annihilator_rat ?_) s₀ frame_residual (by simp) ⟨fun z => s₀.1 (by rw [← one_mulVec D₀.y₀, z, zero_mulVec]),
    mul_one _, by simp⟩ (fun W k => J.exists_algebra_map_of_fraction_presentations W fun x m => ⟨(k x m).2.1, fun v p => (k x m).2.2 v p (by rw [extension_one, one_mulVec])⟩) D ι X 1 s l' eval_eq_zero_of_aeval_eq_zero_of_indep
    (by simp) (by simp) 1 1 weighted_projectors_mul_inverse (by rw [extension_one]) ⟨⟨weighted_projectors_mul_inverse, by simp⟩, mul_one _, one_mulVec _, by rw [one_mulVec]; exact eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1 _ frame_residual⟩ Z k f com_109 m.1
    (fun y m => b y m.1) x ⟨t.1, one_mulVec x⟩ t).imp fun _ => And.right
  have : 1 ≤ R := le_trans (by norm_num) a.1
  rw [one_apply]
  split_ifs
  exacts [⟨this, this⟩, ⟨R.zero_le, this⟩]
theorem bound_of_presentation_embedding (eval_eq_zero_of_aeval_eq_zero_of_indep : is_adjoint_weight_basis.integral_differentiability_condition) (hk : is_adjoint_weight_basis.differential_integrality_condition_3) {y₀ t₀} (c : polynomial_differentiation_condition_1.CutOutInWeight_1 D₀ y₀ t₀) (ay : dependent_automorphy_entries ℝ R y₀) (sq : ∀ i, IteratedIdealBounds R (t₀ i)) (D : IsHypersurfacePresentation) (ι X t) (s : valuative_differential_condition D)
    (l' : D.n ≤ n) (b : bounded_presentation_embedding D₀ D ι X X) (e : W.determinant_product_equations D ι t₀ t) (i : Fin 2) : is_adjoint_weight_basis.matrix_pair_bound (A 892 R) D X t i := by
  intro B Z k f com_109 hf u affine_lie_morphism_of_torsion_fixed x m norm_sq_mul_pow_le_sum_of_squares exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨_, _, -, hB⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D₀ y₀ t₀ c n
  obtain ⟨_, hH⟩ := hk n
  obtain ⟨-, -, ty, -, q⟩ := (hB D ι X t s l' b e).2.2.2 i
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := q B u affine_lie_morphism_of_torsion_fixed
  obtain ⟨α, ⟨-, g, -⟩, eα⟩ := affine_lie_morphism_of_torsion_fixed
  have bounded_relation_complexity_of_section_coordinate : analytic_on_complex_ball.differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over α) := connectedComponentIn_subset {g : transform_compatible D.n ℝ | analytic_on_complex_ball.differential_height_family_condition D g} 1 g
  have h_loc_10783 : bifiltration_and_deriv_compatibility_of_over u * bifiltration_and_deriv_compatibility_of_over α = bifiltration_and_deriv_compatibility_of_over α * bifiltration_and_deriv_compatibility_of_over (t i) := by rw [← is_adjoint_weight_basis.rational_matrix_extension_mul, ← is_adjoint_weight_basis.rational_matrix_extension_mul, eα]
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := c.nd i
  exact h D₀ y₀ (t₀ i) P n R a l ay (sq i) c.exists_limit_polynomial_system.1 c.exists_limit_polynomial_system.2.2.2 (c.inv i).2.2.1 ⟨p2, projection_eq_of_bracket_eq_zero, is_adjoint_weight_basis.commute_with_real_ad D₀ P p1⟩ transpose_mul_form_eq_form_mul D ι X (t i) s l' b
    (e i).1 (e i).2 _ _ bounded_relation_complexity_of_section_coordinate.1 h_loc_10783 ⟨(hH D X l' s b.2.2.2.2.1 _ u 0 0 u1 triple_sub_one_mul_eq_zero).1, by rw [← is_adjoint_weight_basis.rational_matrix_extension_mul, mem_subfield_of_algebraic_sequence, extension_one], by
      rw [mulVec_mulVec, h_loc_10783, ← mulVec_mulVec]; exact congrArg _ ty, bounded_relation_complexity_of_section_coordinate.2 _ (b.2.2.2.1 _ c.exists_limit_polynomial_system.2.2.2)⟩ Z k f com_109 hf norm_sq_mul_pow_le_sum_of_squares x m exists_rational_intertwiner_of_weight_vanishing

end PolynomialMethods.W.AnalyticMap
