import P.WeightPairingOfTwistedConjugacy_M52665
import P.MapPowAndAevalOfMapMulRight_M29272
import P.ExistsUniformResidueBound_M58449
import P.ExistsIntegralAdjointSeparator_M62955
import P.AevalPreservesCongruence_M51751
import P.FgAdjoinAndIsTranscendenceBasis_M67993
import P.HypersurfaceAnalyticMatrixCondition_M88707
import P.LieNormBound_M15518
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open Matrix Complex Filter Topology Metric finite_scale_index.L
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation} {g g' : transform_compatible D.n ℝ} {y : complex_coordinate_condition D.n ℝ}

theorem permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion := N.AnalyticDerivative_5.mem_of_iterate_smul_relation hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2
theorem real_matrix_cast_mul (g g' : transform_compatible D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem map_of_real_mul_eq_one (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← real_matrix_cast_mul, e]; exact Matrix.map_one _ ofReal_zero ofReal_one
theorem product_automorphism_of_real_1 (a : ProductFieldAutomorphism D g) : ProductFieldAutomorphism D (g.map ofReal) := by
  refine ⟨isUnit_det_of_right_inverse (map_of_real_mul_eq_one (mul_nonsing_inv g a.1)), fun x => ?_⟩
  have h1 : ∀ v, g.map ofReal * ad D.L ℂ (block_mem_lie_algebra_iff v) = ad D.L ℂ (g.map ofReal *ᵥ block_mem_lie_algebra_iff v) * g.map ofReal := fun v => by
    rw [← complexify_mul_vec_1, ad_complexification, ad_complexification, ← real_matrix_cast_mul, ← real_matrix_cast_mul, a.2]
  rw [show x = block_mem_lie_algebra_iff (fun i => (x i).re) + I • block_mem_lie_algebra_iff fun i => (x i).im from funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I]]
  simp only [mulVec_add, mulVec_smul, ad_add_3, ad_smul_of_comm_ring, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]
theorem real_pair_transform_of_mul_vec (a : differential_height_family_condition D g) (hy : y ∈ D.X) : real_pair_transform_condition D (g.map ofReal) y (g *ᵥ y) :=
  ⟨a.2 y hy, by rw [complexify_mul_vec_1, sub_self, mulVec_zero]⟩
theorem finite_family_condition_mul (h : differential_height_family_condition D g) (h' : differential_height_family_condition D g') : differential_height_family_condition D (g * g') :=
  ⟨N.AnalyticDerivatives.matrix_condition_mul_1 h.1 h'.1, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem exists_matrix_transport (hy : y ∈ D.X) : ∃ g g', differential_height_family_condition D g ∧ differential_height_family_condition D g' ∧ g * g' = 1 ∧ g *ᵥ D.y₀ = y := by
  obtain ⟨Y, -, -, e⟩ := (lie_norm_bound _ D.L _ D.mem).2.2.2.2.2.1 y hy
  exact ⟨_, _, exp_ad_preserves_locus D Y, exp_ad_preserves_locus D (-Y), by rw [ad_neg_2]; exact exp_mul_exp_neg _, e.symm⟩
theorem lift_satisfies_family_condition {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) : differential_height_family_condition D (exists_congruent_lift_of_small_coordinates ℝ γ) :=
  ⟨⟨isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul γ).1, mul_ad_eq_ad_mul h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩
theorem finite_family_of_inverse_lift {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) : differential_height_family_condition D (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹) :=
  inv_eq_right_inv (lift_mul_inv_and_inv_mul (R := ℝ) γ).1 ▸ analytic_on_complex_ball.P.finite_family_inv (lift_satisfies_family_condition h)
theorem quadratic_embedding_mul_vec {G G' : transform_compatible D.n ℂ} (a : ProductFieldAutomorphism D G) (e : G * G' = 1) (Z : complex_coordinate_condition D.n ℂ) : D.e2 (G *ᵥ Z) = G * (D.e2 Z * G') := by
  have e' := mul_eq_one_comm.1 e
  rw [IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq a.2 e]
  simp only [sq, mul_add, add_mul, one_mul, e, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc G' G, e', one_mul]
theorem abs_mul_vec_apply_le {n : ℕ} {M : transform_compatible n ℝ} {K : ℝ} (h : ∀ i j, |M i j| ≤ K) (v : complex_coordinate_condition n ℝ) (i : Fin n) : |(M *ᵥ v) i| ≤ n * (K * ‖v‖) := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => |M i k * v k|) (K * ‖v‖) fun k _ => by
    rw [abs_mul]
    exact mul_le_mul (h i k) (norm_le_pi_norm v k) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Finset.abs_sum_le_sum_abs (fun k => M i k * v k) Finset.univ).trans this
theorem theta_height_invariant {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {M : ℕ} (hb : D.Base M θ 𝒯) (hy : y ∈ D.X)
    {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : H.theta_family_height D θ 𝒯 (arithmeticAction_1 γ y) = H.theta_family_height D θ 𝒯 y := by
  obtain ⟨s, s0, e⟩ := (hb.sep y hy _ (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level h) hy)).2 ⟨γ, h, rfl⟩
  simp only [H.theta_family_height, e, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

end finite_scale_index.Z.PolynomialDifferentials_2
