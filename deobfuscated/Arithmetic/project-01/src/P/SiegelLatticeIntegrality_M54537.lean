import P.PolynomialExpressionBoundMapOfMonomial_M22286
import P.EmbeddingConjugationApply_M48643
import P.ConjugateAdCubeEqSelf_M42217
import P.ExistsCommonPolynomialDenominator_M63649
import P.ExistsLatticeReprOfMem_M83603
import P.EqOfScaleEstimateEq_M59915
import P.PeriodMatrixCompatibility_M53693
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights_1.P.TorsionMatrices
open Matrix is_dependent_over_set ComplexArithmetic.K PlaneCurveParametrizationData TorsionPoints_1.P.FiniteMatrixFamily_1
open TorsionPoints_1 (local_parameter local_parameter_mul local_parameter_add)
open SiegelGeometry (power_series_order_ideal exi_130 derivation_to_triples finite_type_of_open_fiber_point)
open int_106 (Alg_100)
variable {h : ℕ} {W : SiegelGeometry.WittCoordinateLift h}

theorem sub_mem_of_equal_images {e : Alg_100 →+* ℂ} {ε θ c} (dyadic_quadratic_valuation_bound : PadicComplexRealization e W c ε θ) {a b : auxiliary_index_type (Fin h)} (q : exists_homogeneous_polynomial_over_algebra 4 ε θ a = exists_homogeneous_polynomial_over_algebra 4 ε θ b) :
    a - b ∈ NondegenerateAdjointRepresentation (Fin h) := by
  have v : ∀ a, ComplexArithmetic.K.exi_110 4 W (chain_of_injective_reindexing a) = c • (e ∘ exists_homogeneous_polynomial_over_algebra 4 ε θ a) := fun a => by
    rw [← DualLieFrames.T.SchemeDifferentials.reindex_reduction_eq]
    funext i
    simp only [exists_homogeneous_polynomial_over_algebra, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, ← dyadic_quadratic_valuation_bound.ex, map_mul, Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  obtain ⟨l, hl⟩ := DualLieFrames.T.SchemeDifferentials.inj dyadic_quadratic_valuation_bound.sg (a := chain_of_injective_reindexing a) (a' := chain_of_injective_reindexing b) (c := 1) (by rw [one_smul, v, v, q])
  refine IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, ?_⟩
  rw [← add_sub_cancel_left (chain_of_injective_reindexing b) (exists_kernel_vector_or_bounded_multiplier l), ← hl]
  ext <;> simp [chain_of_injective_reindexing]

theorem nsmul_mem_adjoint_locus {N N' : ℕ} (d : N ∣ N') {a : auxiliary_index_type (Fin h)} (ha : N • a ∈ NondegenerateAdjointRepresentation (Fin h)) : N' • a ∈ NondegenerateAdjointRepresentation (Fin h) := by
  obtain ⟨m, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha m

theorem exists_level_compatible_map {e : Alg_100 →+* ℂ} {ε θ c} (dyadic_quadratic_valuation_bound : PadicComplexRealization e W c ε θ) (k : IntermediateField ℚ Alg_100)
    (H : ∀ (s : Alg_100 ≃ₐ[k] Alg_100) (N : ℕ), N ≠ 0 → ∃ U, DualLieFrames.ContinuousAutomorphismLift ε θ s (32 * N) U ∧
      ∀ a, N • a ∈ NondegenerateAdjointRepresentation (Fin h) → s ∘ exists_homogeneous_polynomial_over_algebra 4 ε θ a = exists_homogeneous_polynomial_over_algebra 4 ε θ (U a)) : TorsionPoints_1.Over (k.map e.toRatAlgHom) W := by
  refine ⟨dyadic_quadratic_valuation_bound.sg, fun σ hσ => ?_⟩
  choose! U hU using H (TorsionPoints_1.P.BasedComparisonFamily.g e (k := k.map e.toRatAlgHom) (fun x => ⟨x, x.2, rfl⟩)
    ⟨σ, (mem_fixingSubgroup_iff (RingAut ℂ)).2 hσ⟩)
  have d : ∀ N : ℕ, N ∣ 32 * N := fun N => dvd_mul_left N 32
  obtain ⟨u, mk, -⟩ := sum_abs_log_finite_places_le dyadic_quadratic_valuation_bound (σ := σ) (fun x => TorsionPoints_1.P.BasedComparisonFamily.embedding_conjugation_apply e σ x) U
    (fun N n => ⟨(hU N n).1.1, fun a ha => ⟨((hU N n).1.2 a (nsmul_mem_adjoint_locus (d N) ha)).1,
      fun b hb => ((hU N n).1.2 a (nsmul_mem_adjoint_locus (d N) ha)).2 b (nsmul_mem_adjoint_locus (d N) hb)⟩⟩)
    fun N N' n' exists_continuous_polynomial_divided_difference a ha => sub_mem_of_equal_images dyadic_quadratic_valuation_bound (((hU N (ne_zero_of_dvd_ne_zero n' exists_continuous_polynomial_divided_difference)).2 a ha).symm.trans ((hU N' n').2 a (nsmul_mem_adjoint_locus exists_continuous_polynomial_divided_difference ha)))
  refine ⟨W, u, 1, mk, ?_⟩
  have o : SiegelGeometry.exists_derivation_over_algebraic_extension (1 : SiegelGeometry.GermExpressionBound h).1 = 1 := by
    ext i l
    simp [SiegelGeometry.exists_derivation_over_algebraic_extension, one_apply]
  rw [(SiegelGeometry.nondegenerate_matrix_conditions_hold h).1, o]
  exact ((SiegelGeometry.nondegenerate_matrix_conditions_hold h).2.2.1 W).1

def siegel_lattice_integrality (y : power_series_order_ideal h → ℝ) : V (Fin h) := (-(y ∘ .inr), y ∘ .inl)
theorem siegel_lattice_map_surjective (a : V (Fin h)) : ∃ y, siegel_lattice_integrality y = a := ⟨Sum.elim a.2 (-a.1), by ext <;> simp [siegel_lattice_integrality]⟩
theorem lattice_map_eq_mul_vec (W : SiegelGeometry.WittCoordinateLift h) (y : power_series_order_ideal h → ℝ) : eve_101 W (siegel_lattice_integrality y) = derivation_to_triples W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [eve_101, siegel_lattice_integrality, derivation_to_triples, ComplexArithmetic.K.complex_of_rooted_direction_system, mulVec, dotProduct, one_apply, add_comm]
theorem siegel_pairing_eq_dot_product (x y : power_series_order_ideal h → ℝ) : sym (siegel_lattice_integrality x) (siegel_lattice_integrality y) = x ⬝ᵥ local_parameter ℝ (-J (Fin h) ℤ) *ᵥ y := by
  simp [sym, siegel_lattice_integrality, J, dotProduct, mulVec, one_apply, add_comm]
theorem injective_period_matrix_mul_vec (s : W ∈ exi_130 h) : Function.Injective fun x : power_series_order_ideal h → ℝ => derivation_to_triples W *ᵥ fun i => (x i : ℂ) := fun x y e => by
  have := DualLieFrames.T.eq_of_scale_estimate_eq s ((lattice_map_eq_mul_vec W x).trans (e.trans (lattice_map_eq_mul_vec W y).symm))
  ext (i | i)
  exacts [congrFun (congrArg Prod.snd this) i, neg_injective (congrFun (congrArg Prod.fst this) i)]
theorem period_matrix_mul_inclusion : derivation_to_triples W * (fromRows 1 0 : Matrix (power_series_order_ideal h) (Fin h) ℝ).map Complex.ofReal = 1 := by
  ext i l
  simp [derivation_to_triples, mul_apply, one_apply, apply_ite Complex.ofReal]

def period_embedding_of_projective_criterion (b : SiegelGeometry.upper_half_plane_relation h ℤ) : auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin h) := co.toLinearMap ∘ₗ (local_parameter ℚ b).mulVecLin ∘ₗ co.symm.toLinearMap
theorem period_embedding_coordinates (b : SiegelGeometry.upper_half_plane_relation h ℤ) (y : power_series_order_ideal h → ℚ) : period_embedding_of_projective_criterion b (co y) = co (local_parameter ℚ b *ᵥ y) := by simp [period_embedding_of_projective_criterion]
def period_linear_action : SiegelGeometry.upper_half_plane_relation h ℤ →+ (auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin h)) := .mk' period_embedding_of_projective_criterion fun a b => LinearMap.ext fun v => by
  obtain ⟨y, rfl⟩ := co.surjective v
  rw [LinearMap.add_apply, period_embedding_coordinates, period_embedding_coordinates, period_embedding_coordinates, local_parameter_add, add_mulVec, map_add]
theorem projective_embedding_mem (b : SiegelGeometry.upper_half_plane_relation h ℤ) : ∀ l ∈ NondegenerateAdjointRepresentation (Fin h), period_embedding_of_projective_criterion b l ∈ NondegenerateAdjointRepresentation (Fin h) := fun l m => by
  obtain ⟨y, rfl⟩ := co.surjective l
  obtain ⟨z, rfl⟩ := integral_representation_iff_exists_int_coeff.1 m
  rw [period_embedding_coordinates]
  exact integral_representation_iff_exists_int_coeff.2 ⟨b *ᵥ z, by ext i; simp [mulVec, dotProduct]⟩
theorem exists_period_preimage_1 (y : auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin h)) (hy : ∀ l ∈ NondegenerateAdjointRepresentation (Fin h), y l ∈ NondegenerateAdjointRepresentation (Fin h)) : ∃ a, period_embedding_of_projective_criterion a = y := by
  choose m hm using fun k : power_series_order_ideal h => integral_representation_iff_exists_int_coeff.1 (show co (co.symm (y (co (Pi.single k 1)))) ∈ _ by
    rw [co.apply_symm_apply]
    exact hy _ (integral_representation_iff_exists_int_coeff.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
  refine ⟨(of m)ᵀ, LinearMap.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := co.surjective v
  have : local_parameter ℚ (of m)ᵀ = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ y ∘ₗ co.toLinearMap) := by
    ext i k
    simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
  rw [period_embedding_coordinates, this, LinearMap.toMatrix'_mulVec]
  exact co.apply_symm_apply _
theorem commute_local_parameter_pow (s : W ∈ exi_130 h) {a : SiegelGeometry.upper_half_plane_relation h ℤ} (l : period_matrix_compatibility W W (period_embedding_of_projective_criterion a)) : local_parameter ℝ a * -SiegelGeometry.complex_of_rooted_direction_system W = -SiegelGeometry.complex_of_rooted_direction_system W * local_parameter ℝ a := by
  obtain ⟨N, hN⟩ := l
  exact polynomial_expression_bound_map_of_monomials s (complexify_eq_imaginary_smul s) (injective_period_matrix_mul_vec s) (N := N) (D := 1) fun x => by rw [one_smul, ← complex_coordinates_eq_matrix_mul, ← complex_coordinates_eq_matrix_mul, ← period_embedding_coordinates, hN]

theorem symplectic_inverse_parameter_identity (s : W ∈ exi_130 h) {b : SiegelGeometry.upper_half_plane_relation h ℤ} (c : local_parameter ℝ b * -SiegelGeometry.complex_of_rooted_direction_system W = -SiegelGeometry.complex_of_rooted_direction_system W * local_parameter ℝ b) :
    (local_parameter ℝ b)ᵀ * finite_type_of_open_fiber_point W * local_parameter ℝ b = finite_type_of_open_fiber_point W * local_parameter ℝ (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)) := by
  have o : -J (Fin h) ℤ * J (Fin h) ℤ = 1 := by rw [Matrix.neg_mul, J_squared, neg_neg]
  rw [← TorsionPoints_1.P.ExtendedDifferentialHypotheses.coordinate_matrix_block_factorization s, Matrix.mul_assoc (-SiegelGeometry.complex_of_rooted_direction_system W)ᵀ, ← local_parameter_mul, ← Matrix.mul_assoc (-J (Fin h) ℤ), o, Matrix.one_mul,
    local_parameter_mul, local_parameter_mul, ← Matrix.mul_assoc (local_parameter ℝ b)ᵀ, ← transpose_mul, ← c, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem analytic_bound_of_arithmetic_data (s : W ∈ exi_130 h) {b : SiegelGeometry.upper_half_plane_relation h ℤ} {N : SiegelGeometry.WittCoordinateLift h} {C : ℝ} (c : local_parameter ℝ b * -SiegelGeometry.complex_of_rooted_direction_system W = -SiegelGeometry.complex_of_rooted_direction_system W * local_parameter ℝ b)
    (hN : ∀ x : power_series_order_ideal h → ℝ, (derivation_to_triples W *ᵥ fun i => ((local_parameter ℝ b *ᵥ x) i : ℂ)) = N *ᵥ derivation_to_triples W *ᵥ fun i => (x i : ℂ))
    (hq : ∀ x, (local_parameter ℝ b *ᵥ x) ⬝ᵥ finite_type_of_open_fiber_point W *ᵥ (local_parameter ℝ b *ᵥ x) ≤ C * (x ⬝ᵥ finite_type_of_open_fiber_point W *ᵥ x)) :
    (∀ a, eve_101 W (chain_of_injective_reindexing (period_embedding_of_projective_criterion b a)) = N *ᵥ eve_101 W (chain_of_injective_reindexing a)) ∧ ∀ a a' v v', eve_101 W a' = Complex.I • eve_101 W a →
      eve_101 W v = N *ᵥ eve_101 W a → eve_101 W v' = N *ᵥ eve_101 W a' → sym v' v ≤ C * sym a' a := by
  refine ⟨fun a => ?_, fun a a' v v' e1 e2 spe_100 => ?_⟩
  · obtain ⟨y, rfl⟩ := co.surjective a
    rw [period_embedding_coordinates, complex_coordinates_eq_matrix_mul, complex_coordinates_eq_matrix_mul]
    have := hN fun i => (y i : ℝ)
    simp only [Complex.ofReal_ratCast] at this
    rw [← this]
    congr 1
    ext i
    simp [mulVec, dotProduct]
  obtain ⟨x, rfl⟩ := siegel_lattice_map_surjective a
  obtain ⟨x', rfl⟩ := siegel_lattice_map_surjective a'
  obtain ⟨w, rfl⟩ := siegel_lattice_map_surjective v
  obtain ⟨w', rfl⟩ := siegel_lattice_map_surjective v'
  rw [lattice_map_eq_mul_vec, lattice_map_eq_mul_vec] at e1 e2 spe_100
  obtain rfl : x' = (-SiegelGeometry.complex_of_rooted_direction_system W) *ᵥ x := injective_period_matrix_mul_vec s (e1.trans (by
    rw [← smul_mulVec, ← complexify_eq_imaginary_smul s, ← mulVec_mulVec]
    refine congrArg (derivation_to_triples W *ᵥ ·) (funext fun i => ?_)
    generalize -SiegelGeometry.complex_of_rooted_direction_system W = j
    simp [mulVec, dotProduct]))
  obtain rfl : w = local_parameter ℝ b *ᵥ x := injective_period_matrix_mul_vec s (e2.trans (hN x).symm)
  obtain rfl : w' = local_parameter ℝ b *ᵥ (-SiegelGeometry.complex_of_rooted_direction_system W) *ᵥ x := injective_period_matrix_mul_vec s (spe_100.trans (hN _).symm)
  have q : ∀ z, sym (siegel_lattice_integrality ((-SiegelGeometry.complex_of_rooted_direction_system W) *ᵥ z)) (siegel_lattice_integrality z) = z ⬝ᵥ finite_type_of_open_fiber_point W *ᵥ z := fun z => by
    rw [siegel_pairing_eq_dot_product, ← TorsionPoints_1.P.ExtendedDifferentialHypotheses.coordinate_matrix_block_factorization s, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  rw [mulVec_mulVec, c, ← mulVec_mulVec, q, q]
  exact hq x

end CanonicalHeights_1.P.TorsionMatrices
