import P.UniformBoundSelfAdjointIntegralMatrix_M10432
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.ExpMulExpNeg_M62028
set_option autoImplicit false

noncomputable section
namespace finite_scale_index.R
open Matrix finite_scale_index.L
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)
open scoped Kronecker
variable {n : ℕ} {L : IntegralLieBracket n} {y z : complex_coordinate_condition n ℝ}

def galois_level_intertwining_congruence : Prop := ∀ n (L : IntegralLieBracket n), ∀ y ∈ homogeneous_system_of_integral_extension L, ∀ y' ∈ homogeneous_system_of_integral_extension L,
  ∃ Y, ∃ z ∈ homogeneous_system_of_integral_extension L, affine_map_intertwines L z = affine_map_intertwines L y ∧ y' = NormedSpace.exp (ad L ℝ Y) *ᵥ z
theorem eventually_polynomial_condition (h : y ∈ homogeneous_system_of_integral_extension L) : {z ∈ homogeneous_system_of_integral_extension L | affine_map_intertwines L z = affine_map_intertwines L y}.Finite := by
  have sq : ∀ z, affine_map_intertwines L z = affine_map_intertwines L y → ad L ℝ z * ad L ℝ z = ad L ℝ y * ad L ℝ y := fun z e => by
    rw [← pow_two, ← pow_two]; exact smul_right_injective _ (two_ne_zero' ℝ) (add_left_cancel e)
  have q : ∀ v, affine_map_intertwines L y *ᵥ v = v → v ⬝ᵥ (-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y)) *ᵥ v = -(ad L ℝ v * ad L ℝ v).trace := fun v e => by
    rw [neg_mulVec, ← mulVec_mulVec, e, dotProduct_neg, dot_killing_mul_vec_eq_trace_2]
  refine eq_or_square_valuation_lt_one (Q := -(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y)) h.2 (fun z p => (q z (p.2 ▸ affine_matrix_mul_vec_self)).trans (by rw [sq z p.2]))
    fun z p w r d => by_contra fun ne => ?_
  have zero_free_polydisc_iff_ring_bifiltration := h.2.dotProduct_mulVec_pos (sub_ne_zero.2 ne)
  have e := q (z - w) (by rw [mulVec_sub, show affine_map_intertwines L y *ᵥ z = z from p.2 ▸ affine_matrix_mul_vec_self, ← r.2, affine_matrix_mul_vec_self])
  have c0 : ad L ℝ z *ᵥ w = 0 := by
    have : ad L ℝ z ^ 3 *ᵥ w = 0 := by
      rw [pow_succ', pow_two, sq z p.2, ← sq w r.2, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_self_1, mulVec_zero, mulVec_zero]
    rwa [p.1.1, neg_mulVec, neg_eq_zero] at this
  have c1 := ad_mul_vec_eq_commutator (L := L) z w
  rw [c0, ad_zero_2, eq_comm, sub_eq_zero] at c1
  have c2 := (sq w r.2).trans (sq z p.2).symm
  have curve_point_vanishing_of_fiber_hypotheses := p.1.1
  have valuation_extension_of_approximation := r.1.1
  rw [ad_sub_1] at e
  generalize ad L ℝ z = A, ad L ℝ w = B at *
  have integer_ring_criterion_of_saturation : A * (A * B) = -B := by rw [← mul_assoc, ← c2, ← valuation_extension_of_approximation, pow_three']
  obtain ⟨k, -, hk⟩ := exists_nat_trace_of_idempotent (e := (2 : ℝ)⁻¹ • (A * B - A * A)) (by
    have curve_point_bound_of_auxiliary_bounds : ∀ X, B * (A * X) = A * (B * X) := fun X => by rw [← mul_assoc, ← c1, mul_assoc]
    rw [pow_three] at curve_point_vanishing_of_fiber_hypotheses
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, curve_point_bound_of_auxiliary_bounds, c2, ← c1, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, mul_neg]
    module)
  rw [mul_sub, sub_mul, sub_mul, c2, ← c1] at e
  simp only [trace_sub, trace_smul, smul_eq_mul] at e hk
  have com_109 : (0 : ℝ) < k := by have := zero_free_polydisc_iff_ring_bifiltration.trans_eq e; linarith
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k := by exact_mod_cast com_109
  linarith
theorem mul_vec_mem_of_preserves_relations {g g' : transform_compatible n ℝ} (a : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) (h : y ∈ homogeneous_system_of_integral_extension L) (p : g *ᵥ y ∈ prime_quotient_substitution_relations L z) {x} (hx : x ∈ prime_quotient_substitution_relations L y) :
    g *ᵥ x ∈ prime_quotient_substitution_relations L z := by
  rw [prime_quotient_substitution_relations, connectedComponentIn_eq p]
  have s : g.mulVec '' homogeneous_system_of_integral_extension L ⊆ homogeneous_system_of_integral_extension L := by rintro _ ⟨v, m, rfl⟩; exact a.homogeneous_system_of_integral_extension e m
  exact connectedComponentIn_mono _ s
    (ContinuousOn.image_connectedComponentIn_subset (f := g.mulVec)
      g.mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)
theorem mul_vec_mem_substitution_relations {g g' : transform_compatible n ℝ} (a : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) (h : y ∈ homogeneous_system_of_integral_extension L) (p : g *ᵥ y ∈ prime_quotient_substitution_relations L z) {x}
    (hx : x ∈ prime_quotient_substitution_relations L z) : g' *ᵥ x ∈ prime_quotient_substitution_relations L y :=
  mul_vec_mem_of_preserves_relations (a.exi_104 e) (mul_eq_one_comm.1 e) (a.homogeneous_system_of_integral_extension e h)
    (by rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; exact mem_connectedComponentIn h)
    (by rwa [prime_quotient_substitution_relations, ← connectedComponentIn_eq p])
variable (L) in
def pair_indexed_matrix (R : Type) [CommRing R] : Matrix (Fin n) (Fin n × Fin n) R := of fun k p => (L.c p.1 k p.2 : R)
theorem map_lie_automorphism_iff {R : Type} [CommRing R] {g : transform_compatible n R} : SurjectiveParabolicLieEndomorphism L g ↔ g * pair_indexed_matrix L R = pair_indexed_matrix L R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * pair_indexed_matrix L R) k (i, j) := fun i k j => by
    simp [ad, pair_indexed_matrix, mul_apply, Pi.single_apply]
  have e2 : ∀ i k j, (ad L R (g *ᵥ Pi.single i 1) * g) k j = (pair_indexed_matrix L R * (g ⊗ₖ g)) k (i, j) := fun i k j => by
    simp [ad, pair_indexed_matrix, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, e2], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, e2])
theorem map_ad_intertwining {g : transform_compatible n ℤ} (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (real_matrix_of_int g) := map_lie_automorphism_iff.2 (by
  ext k p; simpa [mul_apply, pair_indexed_matrix, real_matrix_of_int] using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (map_lie_automorphism_iff.1 h) k) p))
theorem integer_matrix_certificate_spec (h : y ∈ homogeneous_system_of_integral_extension L) : (affine_map_intertwines L y)ᵀ * scaled_mul_mem_filtration L ℝ = scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y := by
  rw [← mul_one (_ * scaled_mul_mem_filtration L ℝ), ← intertwiner_mul_self h.1, ← mul_assoc, (parabolic_lie_automorphism_affine h.1).scaled_mul_mem_filtration (intertwiner_mul_self h.1)]
theorem finite_transformed_bracket_matrices (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) (D : IsHypersurfacePresentation) {c : ℝ} (hc : 0 < c) :
    {β | ∃ P y, D.CompatibleValuationFamily P c y ∧ β = P⁻¹.1 * pair_indexed_matrix D.L ℤ * (P.1 ⊗ₖ P.1)}.Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  have exists_bounded_integer_kernel_generators : real_matrix_of_int (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℝ := by ext; simp [real_matrix_of_int, scaled_mul_mem_filtration]
  have transfer_of_algebraic_independent_images : ∀ A : transform_compatible D.n ℤ, real_matrix_of_int (A ⊗ₖ A) = real_matrix_of_int A ⊗ₖ real_matrix_of_int A := fun A => by ext; simp [real_matrix_of_int]
  obtain ⟨d, K', d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (scaled_mul_mem_filtration D.L ℝ ⊗ₖ scaled_mul_mem_filtration D.L ℝ) * real_matrix_of_int K' = (d : ℝ) • 1 :=
    ⟨(scaled_mul_mem_filtration D.L ℤ ⊗ₖ scaled_mul_mem_filtration D.L ℤ).det, adjugate (scaled_mul_mem_filtration D.L ℤ ⊗ₖ scaled_mul_mem_filtration D.L ℤ), by
      have : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun e => killing_det_ne_zero (R := ℝ) D.mem (by rw [← exists_bounded_integer_kernel_generators, real_matrix_of_int, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← exists_bounded_integer_kernel_generators, ← transfer_of_algebraic_independent_images, ← real_matrix_of_int_mul, mul_adjugate]
      generalize (scaled_mul_mem_filtration D.L ℤ ⊗ₖ scaled_mul_mem_filtration D.L ℤ).det = e
      ext a b; simp only [real_matrix_of_int, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (pair_indexed_matrix D.L ℤ)ᵀ * scaled_mul_mem_filtration D.L ℤ)) (d • pair_indexed_matrix D.L ℤ) 0 := ⟨_, rfl⟩
  obtain ⟨C, H⟩ := uniform_bound_self_adjoint_integral_matrix det_102 ((Fin D.n × Fin D.n) ⊕ Fin D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(real_matrix_of_int A * real_matrix_of_int A).trace| + 1))
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset ?_
  rintro _ ⟨P, y, ⟨hy, χ, w⟩, rfl⟩ i j
  have p := local_approximation_bound.mem_homogeneous_system hy
  have twm_100 := ((mul_vec_eq_zero_of_det_ne_zero _ _ c _ χ hc w).2 _ χ w).1
  have analytic_tensor_entry := ((mul_vec_eq_zero_of_det_ne_zero _ _ _ _ _ m0 ((mul_vec_eq_zero_of_det_ne_zero _ Unit _ _ _ (pow_pos hc 2) twm_100).1 _ m0 (min_le_right _ _))).2 _ χ
    ((mul_vec_eq_zero_of_det_ne_zero _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.exists_exponential_summability y = -((affine_map_intertwines D.L y)ᵀ * scaled_mul_mem_filtration D.L ℝ) := by rw [integer_matrix_certificate_spec p]; rfl
  have auxiliary_polynomial_substitution_1 : (D.exists_exponential_summability y)ᵀ = D.exists_exponential_summability y := (local_approximation_bound.matrix_pos_def_of_mem hy).1
  have a1 : ((d : ℝ) • pair_indexed_matrix D.L ℝ)ᵀ * D.exists_exponential_summability y = (D.exists_exponential_summability y ⊗ₖ D.exists_exponential_summability y) * -(real_matrix_of_int K' * (pair_indexed_matrix D.L ℝ)ᵀ * scaled_mul_mem_filtration D.L ℝ) := by
    rw [q, show ∀ X : transform_compatible D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (real_matrix_of_int K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (pair_indexed_matrix D.L ℝ), ← map_lie_automorphism_iff.1 (parabolic_lie_automorphism_affine p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.exists_exponential_summability y ⊗ₖ D.exists_exponential_summability y) 0 0 (D.exists_exponential_summability y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show real_matrix_of_int (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (real_matrix_of_int P.1 ⊗ₖ real_matrix_of_int P.1) 0 0 (real_matrix_of_int P.1) by
        ext (a | a) (b | b) <;> simp [real_matrix_of_int]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, real_matrix_of_int] using analytic_tensor_entry) (by
      have := (local_approximation_bound.matrix_pos_def_of_mem hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, auxiliary_polynomial_substitution_1, transpose_transpose] at a2
      rw [show real_matrix_of_int A = fromBlocks 0 (-(real_matrix_of_int K' * (pair_indexed_matrix D.L ℝ)ᵀ * scaled_mul_mem_filtration D.L ℝ)) ((d : ℝ) • pair_indexed_matrix D.L ℝ) 0 by
        rw [hA, ← exists_bounded_integer_kernel_generators]; ext (a | a) (b | b) <;> simp [real_matrix_of_int, pair_indexed_matrix, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this)

end finite_scale_index.R
