import P.BoundedLatticePairs_M92253
import P.MRingComplexityFiltration_M47911
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
open Matrix Complex Filter Topology finite_scale_index.L
variable {D D₁ : IsHypersurfacePresentation} {c z : complex_coordinate_condition D.n ℝ} {w : ℂ → complex_coordinate_condition D.n ℝ}

theorem differentiable_at_of_chart {F} (h : D.DifferentiablePointGerm F) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.X) (d : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0) :
    DifferentiableAt ℂ (fun t => F (w t)) 0 :=
  let ⟨_, p, q⟩ := h
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  (((p _ ⟨_, m 0 o, rfl⟩).comp 0 (d.differentiableWithinAt (s := Metric.ball 0 1)) fun t u => Set.mem_image_of_mem _ (m t u)).congr
    (fun t u => q _ (m t u))
    (q _ (m 0 o))).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
theorem orbit_mem_and_coordinates (a : D.PowerSeriesIntegralModel w) : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0 :=
  (differentiableOn_pi.2 a.1).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
variable (ch : N.analytic_matrix_condition_17)
include ch
theorem homogeneous_relations_change_basis (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (a : D.PowerSeriesIntegralModel w) : DifferentiableAt ℂ (fun t => D.co (w 0) (w t)) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h := a.2.1 0 (Metric.mem_ball_self one_pos)
  have k := ((ch D).1 _ m0).2
  have u : ∀ x ∈ D.X, N.ProductFieldAutomorphism D (D.e2 (D.co D.y₀ x)) := fun x b => (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ m0).2.1 _ (k x b).1)
  obtain ⟨Φ, ana_103, -, ev⟩ := permuted_coordinate_valuation_gap D _ h _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := SurjectiveParabolicLieEndomorphism.exi_104 (u _ h).2 i
  generalize (D.e2 (D.co D.y₀ (w 0)))⁻¹ = B at i i'
  have d : DifferentiableAt ℂ (fun t i j => (D.e2 (D.co D.y₀ (w t)) * B) i j) 0 := differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => by
    have := differentiableAt_pi.1 (orbit_mem_and_coordinates a)
    simp only [IsHypersurfacePresentation.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine (DifferentiableAt.comp 0 (Eq.mpr (congrArg (DifferentiableAt ℂ Φ) i) ana_103.differentiableAt) d).congr_of_eventuallyEq ?_
  filter_upwards [d.continuousAt.tendsto.eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i) (ev _ self_mem_nhdsWithin)),
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with t e b
  have g : N.ProductFieldAutomorphism D (D.e2 (D.co D.y₀ (w t)) * B) := ⟨det_mul _ B ▸ (u _ (a.2.1 t b)).1.mul (isUnit_det_of_left_inverse i), SurjectiveParabolicLieEndomorphism.mul (u _ (a.2.1 t b)).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e g
  rw [(((weighted_projectors_mul_inverse D).2.2 _ h).2.2.2 _ y g e1).1 (w t) (((((weighted_projectors_mul_inverse D).2.2 _ m0).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ (a.2.1 t b)).2.1))]
  exact e2
theorem coordinate_affine_transform {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} (l : Top.AffineLieMorphism D₁ D α z) {x y : complex_coordinate_condition D₁.n ℝ} (hx : x ∈ D₁.X) (hy : y ∈ D₁.X) :
    D.co (exists_positive_trace_ratio α *ᵥ x + z) (exists_positive_trace_ratio α *ᵥ y + z) = (exists_positive_trace_ratio α).map ofReal *ᵥ D₁.co x y := by
  have r : ∀ y, ad D.L ℝ (exists_positive_trace_ratio α *ᵥ y) * exists_positive_trace_ratio α = exists_positive_trace_ratio α * ad D₁.L ℝ y := fun y => by
    have : ∀ i, ad D.L ℝ (exists_positive_trace_ratio α *ᵥ Pi.single i 1) * exists_positive_trace_ratio α = exists_positive_trace_ratio α * ad D₁.L ℝ (Pi.single i 1) := fun i => by
      rw [show Pi.single i (1 : ℝ) = cartier_operator_of_perfect_field (Pi.single i 1) from funext fun j => by simp [cartier_operator_of_perfect_field, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)],
        lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← matrix_transform_mul_1, l.lie]
    rw [pi_eq_sum_univ' y]
    simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, this]
  have a : ∀ y, D.complex_structure_intertwine (exists_positive_trace_ratio α *ᵥ y + z) * (exists_positive_trace_ratio α).map ofReal = (exists_positive_trace_ratio α).map ofReal * D₁.complex_structure_intertwine y := fun y => by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ad_complexification]
    refine (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) ?_).trans (Matrix.map_mul (f := ofRealHom)))
    rw [ad_add_3, Matrix.add_mul, r, l.exists_common_valuation_denominator.1, add_zero]
  have b : D.complex_structure_intertwine (exists_positive_trace_ratio α *ᵥ y + z) *ᵥ block_mem_lie_algebra_iff z = 0 := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ← complexify_mul_vec_1, ad_add_3, add_mulVec, ad_mul_vec_self_1, ad_mul_vec_eq_neg_swap, mulVec_mulVec, l.exists_common_valuation_denominator.1]
    exact funext fun i => by simp [block_mem_lie_algebra_iff]
  have s : block_mem_lie_algebra_iff (exists_positive_trace_ratio α *ᵥ x + z) = (exists_positive_trace_ratio α).map ofReal *ᵥ block_mem_lie_algebra_iff x + block_mem_lie_algebra_iff z := complexify_mul_vec_1 (exists_positive_trace_ratio α) x ▸ funext fun i => ofReal_add _ _
  have d := (((ch D).1 _ (l.mem x hx)).2 _ (l.mem y hy)).2.2.1.isUnit
  have d₁ := (((ch D₁).1 _ hx).2 _ hy).2.2.1.isUnit
  generalize (exists_positive_trace_ratio α).map ofReal = G at a s
  have p : ∀ y, D.pm (exists_positive_trace_ratio α *ᵥ y + z) * G = G * D₁.pm y := fun y => by
    simp only [IsHypersurfacePresentation.pm, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, a]
    rw [← Matrix.mul_assoc, a, Matrix.mul_assoc]
  have q : ∀ y, (1 - D.pm (exists_positive_trace_ratio α *ᵥ y + z)) * G = G * (1 - D₁.pm y) := fun y => by
    rw [Matrix.mul_sub, Matrix.sub_mul, p, Matrix.mul_one, Matrix.one_mul]
  rw [IsHypersurfacePresentation.co, IsHypersurfacePresentation.co, s, mulVec_add, show D.pm (exists_positive_trace_ratio α *ᵥ y + z) *ᵥ block_mem_lie_algebra_iff z = 0 by simp [IsHypersurfacePresentation.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, b], add_zero,
    mulVec_smul]
  simp only [mulVec_mulVec, p]
  have e : (D.pm (exists_positive_trace_ratio α *ᵥ y + z) * D.pm (exists_positive_trace_ratio α *ᵥ x + z) + (1 - D.pm (exists_positive_trace_ratio α *ᵥ y + z)) * (1 - D.pm (exists_positive_trace_ratio α *ᵥ x + z))) * G =
      G * (D₁.pm y * D₁.pm x + (1 - D₁.pm y) * (1 - D₁.pm x)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, p, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, q, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [← nonsing_inv_mul_cancel_left _ (G * (_ * _)) d, ← Matrix.mul_assoc _ G (_ * _), e, Matrix.mul_assoc G, mul_nonsing_inv_cancel_left _ _ d₁]
variable {𝔱 U : RootCorootAxioms D.n} {h_arg_2064 : RootCorootAxioms D₁.n} {φ : Matrix (Fin D.n) (Fin D₁.n) ℤ}
omit ch in
theorem trace_transform_int_cast : exists_positive_trace_ratio (φ.map Int.cast) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem exists_curve_through_base_point (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (l : IntegralMatrixWitness c 𝔱 U D₁ h_arg_2064 φ z) (a : D.PowerSeriesIntegralModel w) (wei_121 : w 0 = c) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.analytic_sequence_of_auxiliary_hypotheses U c) :
    ∃ w₁ : ℂ → complex_coordinate_condition D₁.n ℝ, w₁ 0 = D₁.y₀ ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w₁ t ∈ D₁.X ∧ φ.map Int.cast *ᵥ w₁ t + z = w t) ∧
      ∀ F, D₁.DifferentiablePointGerm F → DifferentiableAt ℂ (fun t => F (w₁ t)) 0 := by
  rw [l.pt.2] at m
  choose! w₁ m1 dot_product_singleton_words using m
  obtain ⟨ψ, e⟩ : ∃ ψ : Matrix (Fin D₁.n) (Fin D.n) ℝ, ψ * φ.map (Int.cast : ℤ → ℝ) = 1 := by
    have : (φᵀ * φ).det ≠ 0 := fun t => by
      obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 t
      exact a (l.affine_lie_morphism_of_torsion_fixed.2.1 ((dotProduct_self_eq_zero.1 (by rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, b, zero_dotProduct])).trans
        (mulVec_zero φ).symm))
    refine ⟨((φᵀ * φ).map (Int.castRingHom ℝ))⁻¹ * φᵀ.map (Int.castRingHom ℝ), ?_⟩
    rw [Matrix.mul_assoc]
    exact (congrArg _ Matrix.map_mul.symm).trans (nonsing_inv_mul _ ((Int.castRingHom ℝ).map_det (φᵀ * φ) ▸ (Int.cast_ne_zero.2 this).isUnit))
  refine ⟨w₁, ?_, fun t b => ⟨m1 t b, dot_product_singleton_words t b⟩, fun F h => differentiable_at_of_chart h m1 ?_⟩
  · simpa only [mulVec_mulVec, e, one_mulVec] using congrArg (ψ *ᵥ ·) (add_right_cancel ((dot_product_singleton_words 0 (Metric.mem_ball_self one_pos)).trans (wei_121.trans l.pt.1)))
  refine (((ψ.map ofReal).mulVecLin.toContinuousLinearMap.differentiableAt).comp 0 (homogeneous_relations_change_basis ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap a)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t b
  show _ = ψ.map ofReal *ᵥ D.co (w 0) (w t)
  rw [wei_121, l.pt.1, ← dot_product_singleton_words t b, ← trace_transform_int_cast, coordinate_affine_transform ch l.affine_lie_morphism_of_torsion_fixed.1 (mem_connectedComponentIn D₁.mem) (m1 t b), mulVec_mulVec, trace_transform_int_cast]
  exact ((congrArg (· *ᵥ _) ((Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) e).trans
    (Matrix.map_one _ ofReal_zero ofReal_one)))).trans (one_mulVec _)).symm
omit ch in
theorem double_pair_locus_fixed (l : IntegralMatrixWitness c 𝔱 U D₁ h_arg_2064 φ z) {α : transform_compatible D.n ℚ} (h : ∀ a ∈ D.exists_common_valuation_denominator U, α *ᵥ a = a) : exists_positive_trace_ratio α *ᵥ z = z := by
  refine (mul_vec_mem_of_generators (W := (exists_positive_trace_ratio α).mulVecLin.eqLocus .id)).2 (fun a b => (lifted_matrix_mul_vec α a).trans (congrArg cartier_operator_of_perfect_field (h a b))) (mem_real_span_of_rational_duals.2 fun ψ => mem_matrix_centralizer_iff.2 fun x b => ?_)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose x' e using hd
  replace e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x' = (d.1 : ℚ) • x := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  obtain ⟨x₁, rfl⟩ := (l.affine_lie_morphism_of_torsion_fixed.2.2 x').1 (e ▸ U.smul_mem _ b)
  refine (smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d.2) : (d.1 : ℚ) ≠ 0)).1 ?_
  rw [← smul_mulVec, ← ad_smul_of_comm_ring, ← e, ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (φ *ᵥ x₁) = φ.map Int.cast *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x₁ from funext ((Int.castRingHom ℚ).map_mulVec φ x₁),
    ← lifted_matrix_mul_vec, mulVec_mulVec, l.affine_lie_morphism_of_torsion_fixed.1.exists_common_valuation_denominator.1, zero_mulVec]
  exact funext fun i => by simp

end finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
