import P.TranscendenceBasisSpecializationStep_M09572

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix Complex finite_scale_index.L finite_scale_index.LT finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module finite_scale_index.fib_100 finite_scale_index.indexed_polynomial_row.R
open polynomial_differentiation_condition_1 (com_124)
open NormedSpace (exp)
section
variable {n : ℕ} {L : IntegralLieBracket n} {e A X : transform_compatible n ℂ} {W C : Submodule ℂ (complex_coordinate_condition n ℂ)}
theorem eigenspace_dimension_drop (a : ∀ v, A *ᵥ A *ᵥ A *ᵥ v = A *ᵥ v) (c : ∀ v, e *ᵥ A *ᵥ v = A *ᵥ e *ᵥ v) (k : ∀ v ∈ W, A *ᵥ v ∈ W)
    (p : ∀ v ∈ W, v - e *ᵥ v ∈ C) (q : ∀ b, ∃ v ∈ W, e *ᵥ v = e *ᵥ b) (d : finrank ℂ ↥(C ⊓ End.eigenspace A.mulVecLin 1) <
      finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ End.eigenspace A.mulVecLin 1)) : ∃ x ∈ W, e *ᵥ x = x ∧ x ≠ 0 := by
  have w : ∀ v, v ∈ End.eigenspace A.mulVecLin 1 ↔ A *ᵥ v = v := fun v => End.mem_eigenspace_iff.trans (by rw [one_smul, mulVecLin_apply])
  by_contra! z
  refine d.not_ge (((Submodule.finrank_mono (t := (W ⊓ End.eigenspace A.mulVecLin 1).map e.mulVecLin) ?_).trans
    (Submodule.finrank_map_le _ _)).trans (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.id - e.mulVecLin).restrict
      fun v u => ⟨p v u.1, (w _).2 (show A *ᵥ (v - e *ᵥ v) = v - e *ᵥ v by rw [mulVec_sub, ← c, (w v).1 u.2])⟩)
      ((injective_iff_map_eq_zero _).2 fun v u => Subtype.ext (z v.1 v.2.1 (sub_eq_zero.1 (congrArg Subtype.val u)).symm))))
  rintro _ ⟨⟨b, rfl⟩, u⟩
  obtain ⟨v, m, r⟩ := q b
  refine ⟨(2 : ℂ)⁻¹ • (A *ᵥ A *ᵥ v + A *ᵥ v), Submodule.smul_mem _ _ ⟨add_mem (k _ (k v m)) (k v m), (w _).2 (by
    rw [mulVec_add, a, add_comm])⟩, ?_⟩
  have := (w _).1 u
  rw [mulVecLin_apply] at this
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, mulVec_add, c, c, r, this, this, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
theorem pow_commutator_linear_remainder {B : transform_compatible n ℝ} (h : X * B.map ofReal = B.map ofReal * X) : X * (exp B).map ofReal = (exp B).map ofReal * X := by
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, (X * (exp B).map ofReal).map φ = ((exp B).map ofReal * X).map φ := fun φ =>
    (map_mul_algebra_map_matrix φ X _).trans ((intertwine_exp ((map_mul_algebra_map_matrix φ X B).symm.trans ((congrArg (·.map φ) h).trans (map_mul_rational φ B X)))).trans (map_mul_rational φ _ X).symm)
  exact Matrix.ext fun i j => Complex.ext (congrFun₂ (q reLm) i j) (congrFun₂ (q imLm) i j)
theorem comparison_map_lie {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (a : complex_coordinate_condition n K) (t : complex_coordinate_condition n ℚ) :
    φ ∘ (ad L K (exists_homogeneous_polynomial_over_algebra K t) *ᵥ a) = ad L ℚ t *ᵥ (φ ∘ a) := by
  rw [ad_base_change_1]
  exact map_sum_mul_of_mem_subfield φ _ a
theorem comp_mem_span_image {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (f : K →+* K') {U : RootCorootAxioms n} {a : complex_coordinate_condition n K}
    (h : a ∈ Submodule.span K (exists_homogeneous_polynomial_over_algebra K '' (U : Set _))) : f ∘ a ∈ Submodule.span K' (exists_homogeneous_polynomial_over_algebra K' '' (U : Set _)) :=
  mem_rat_span_iff_forall_linear.2 fun ψ => mem_rat_span_iff_forall_linear.1 h (ψ ∘ₗ f.toRatAlgHom.toLinearMap)
theorem linear_map_comp_mem_kernel {K : Type} [Field K] [CharZero K] {M : transform_compatible n ℚ} {w : complex_coordinate_condition n K} (h : minpoly_eq_of_monic_irreducible K M *ᵥ w = 0) (φ : K →ₗ[ℚ] ℚ) : M *ᵥ (φ ∘ w) = 0 :=
  (map_sum_mul_of_mem_subfield φ M w).symm.trans ((congrArg (φ ∘ ·) h).trans (funext fun _ => φ.map_zero))
theorem rational_to_complex_eq_base_change (a : complex_coordinate_condition n ℚ) : rational_to_complex_linear n a = exists_homogeneous_polynomial_over_algebra ℂ a := (rational_coordinate_eq_block a).trans (funext fun _ => ofReal_ratCast _)
end
variable {l : ℕ} [Fact l.Prime] {S : DerivationEmbeddingInvariance} {D D₁ : IsHypersurfacePresentation} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {g : transform_compatible D.n ℚ_[l]} {a : complex_coordinate_condition D.n ℚ_[l]}
  {e : transform_compatible D.n ℂ}
theorem padic_subobject_image (valuation_specialization_of_integral_generator : MatrixReduction.even_theta_valuation_condition S) (h : y ∈ D.X) (m : g ∈ eventual_transform_set l (S.C D) k y) {t} (v : t ∈ D.subobject_of_weighted_submodule y) :
    g *ᵥ exists_homogeneous_polynomial_over_algebra ℚ_[l] t ∈ Submodule.span ℚ_[l] (exists_homogeneous_polynomial_over_algebra ℚ_[l] '' (D.subobject_of_weighted_submodule y : Set _)) := by
  obtain ⟨A, A1, A2⟩ := mem_adjoin_iff_exists_preimage (D.subobject_of_weighted_submodule y)
  obtain ⟨d, B, -, d0, q, -⟩ := exists_common_positive_denominator (1 - A) (1 - A)
  obtain ⟨u, ⟨σ, -, p⟩, c⟩ := m
  have e0 : ∀ z, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z ∈ D.subobject_of_weighted_submodule y → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ ((B * u (l ^ j)) *ᵥ z - (0 : transform_compatible D.n ℤ) *ᵥ z) i := fun z w j i => by
    obtain ⟨b, evr_100, blm_100⟩ := valuation_specialization_of_integral_generator D σ y u _ p (small_range_sequence_of_det h) _ (derivation_finset_prod (l := l) j) z w
    have r : B *ᵥ b = 0 := integer_matrix_map_injective (by rw [int_mul_vec_cast_rat, q, smul_mulVec, sub_mulVec, one_mulVec, A2 _ evr_100, sub_self, smul_zero, aeval_complex_zero_iff])
    rw [zero_mulVec, ← r, ← mulVec_mulVec, ← mulVec_sub]
    generalize u (l ^ j) *ᵥ z - b = x at blm_100
    show _ ∣ ∑ i', B i i' * x i'
    exact Finset.dvd_sum fun i' _ => (blm_100 i').mul_left _
  have e1 : (homogeneous_frobenius_lift l B * g) *ᵥ coordinate_lift_mul_vec t = homogeneous_frobenius_lift l (0 : transform_compatible D.n ℤ) *ᵥ coordinate_lift_mul_vec t :=
    coordinate_transform_condition.on ((coordinate_transform_condition.const B).mul (show coordinate_transform_condition (fun j => u (l ^ j)) g from c)) (coordinate_transform_condition.const (l := l) (0 : transform_compatible D.n ℤ)) e0 v
  have e2 : minpoly_eq_of_monic_irreducible ℚ_[l] ((d : ℚ) • (1 - A)) *ᵥ g *ᵥ exists_homogeneous_polynomial_over_algebra ℚ_[l] t = 0 := by
    rw [show homogeneous_frobenius_lift l (0 : transform_compatible D.n ℤ) = 0 from Matrix.map_zero _ Int.cast_zero, zero_mulVec, ← mulVec_mulVec] at e1
    rw [← q, rational_matrix_cast_eq_frobenius_lift]
    exact e1
  generalize g *ᵥ exists_homogeneous_polynomial_over_algebra ℚ_[l] t = w at e2
  refine mem_rat_span_iff_forall_linear.2 fun φ => ?_
  have spe_100 := linear_map_comp_mem_kernel e2 φ
  rw [smul_mulVec, sub_mulVec, one_mulVec] at spe_100
  rw [sub_eq_zero.1 ((smul_eq_zero.1 spe_100).resolve_left (Nat.cast_ne_zero.2 d0.ne'))]
  exact A1 _
theorem iterated_denominator_identity (t1 : polynomial_family_property_1) (valuation_specialization_of_integral_generator : MatrixReduction.even_theta_valuation_condition S) (h : y ∈ D.X) (m : g ∈ eventual_transform_set l (S.C D) k y) (s : RationalMatrixFamilyBounds D.L g a) (κ : ℚ_[l] →+* ℂ) :
    κ ∘ a ∈ exists_uniform_bound_of_small_sq_integral (transcendental_div_of_algebraic_independent D (D.subobject_of_weighted_submodule y) (D.subobject_of_weighted_submodule y) ⊓ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y))) := by
  have o : a ∈ exists_spanning_field_generators D.L (Submodule.span ℚ_[l] (exists_homogeneous_polynomial_over_algebra ℚ_[l] '' (D.subobject_of_weighted_submodule y : Set _))) := mem_generated_space_of_invariant s fun v u => by
    rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ u
    rintro _ ⟨t, v, rfl⟩
    exact padic_subobject_image valuation_specialization_of_integral_generator h m v
  refine mem_cell_iff_scaled_bounds.2 (mem_rat_span_iff_forall_linear.1 (comp_mem_span_image κ (mem_rat_span_iff_forall_linear.2 fun φ => Submodule.mem_inf.2
    ⟨mem_centralizer_bot_iff.2 fun t v => ?_, mem_matrix_centralizer_iff.2 fun t v => ?_⟩)))
  · rw [ad_mul_vec_eq_neg_swap, neg_mem_iff, ← comparison_map_lie, ad_mul_vec_eq_neg_swap]
    exact mem_rat_span_iff_forall_linear.1 (neg_mem (E7.lie_compatible_iff_le_normalizer.1 o _ (Submodule.subset_span ⟨t, v, rfl⟩))) φ
  · rw [← comparison_map_lie, ad_mul_vec_eq_neg_swap, show ad D.L _ a *ᵥ exists_homogeneous_polynomial_over_algebra _ t = 0 from ad_eq_zero_of_fixed s (mul_coordinate_lift_eq_self t1 m (fun t v =>
      mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span v) y (small_range_sequence_of_det h).2.2) v), neg_zero]
    exact funext fun _ => φ.map_zero
omit [Fact l.Prime] in
theorem bracket_block_matrix_formula (h : D.lie_subspace_compatible U y) : ∀ a ∈ transcendental_div_of_algebraic_independent D U U ⊓ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator U), ∀ b ∈ transcendental_div_of_algebraic_independent D U U ⊓ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator U), ad D.L ℚ a *ᵥ b ∈ map_aeval_eq_zero_of_ker_le D (D.aev_100 U) :=
  fun a u b v => by
    obtain ⟨m, p, c, q, r⟩ := Submodule.mem_sup.1 (self_product_le_sup h u.1)
    obtain ⟨m', p', c', q', rfl⟩ := Submodule.mem_sup.1 (self_product_le_sup h v.1)
    rw [mulVec_add, ad_mul_vec_eq_neg_swap a c', mem_matrix_centralizer_iff.1 u.2 c' q', neg_zero, add_zero, ← r, ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap c, mem_matrix_centralizer_iff.1 q m' p', neg_zero,
      add_zero]
    exact le_linearized_chart (Submodule.subset_span ⟨m, p, m', p', rfl⟩)
theorem adjoint_cocharacter_minpoly_identity (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) {b : complex_coordinate_condition D.n (weighted_integrality_condition l)} (H : ∀ A : transform_compatible D.n ℚ, (∀ a, A *ᵥ a ∈ U) → ∀ z ≠ 0,
    hypersurface_coefficient_family {X | ∃ g ∈ eventual_transform_set l (S.C D) k y, X = g.map (ack_lower_bounds l) * minpoly_eq_of_monic_irreducible _ A} (exists_bounded_conjugate_cocharacter (ad D.L _ b) z * minpoly_eq_of_monic_irreducible _ A)) {v} (m : v ∈ transcendence_basis_specialization_step l k y (S.C D))
    (m' : v ∈ Submodule.span (weighted_integrality_condition l) (exists_homogeneous_polynomial_over_algebra _ '' (map_aeval_eq_zero_of_ker_le D U : Set _))) : ad D.L _ b *ᵥ v ∈ transcendence_basis_specialization_step l k y (S.C D) := by
  obtain ⟨A, A1, A2⟩ := mem_adjoin_iff_exists_preimage U
  obtain ⟨f, q⟩ := (Submodule.span_le (p := pow_100 D.L (minpoly_eq_of_monic_irreducible (weighted_integrality_condition l) A))).2 (Set.image_subset_iff.2 fun t r => substitution_mem_of_mem_span (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension]
    exact mul_vec_mem_different_bound (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w)) _) t r) m'
  refine mul_vec_mem_of_fixed_mod_submodule (tendsto_cocharacter_difference_quotient _ tendsto_coeff_sum_smul tendsto_prime_power_bound_zero) fun j => sub_mem ?_ m
  rw [← q _ fun X c => cocharacter_commutes (chain_matrix_conditions_iff_descends.1 c b).symm, ← Submodule.mem_comap]
  refine (H A A1 _ (tendsto_coeff_sum_smul j).2).polynomial_expression_bound_map_of_monomials ?_
  rintro _ ⟨g, u, rfl⟩
  rw [Submodule.mem_comap, q _ (exists_coeff_norm_iff_branched_fiber.1 (map_mem_gluing_group (ack_lower_bounds l) (graded_frame_matrix_comparison.1 (parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub u))))]
  exact mapped_action_mem_specialization (mul_vec_mem_lie_retract tendsto_padic_of_pow_dvd_sub u) v m
theorem exists_theta_mem_mul_with_smul_identity (s : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U))) (h : AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) e) {φ : ThetaOrbitSeparation D₁ D} (lie_hom_of_commutator : Top.U.rectangular_matrix_condition D₁.L D.L φ)
    (weierstrass_invariants_and_torsion_mem : LinearMap.range φ.mulVecLin = U) (κ : ℚ_[l] →+* ℂ) {P : complex_coordinate_condition D₁.n ℚ_[l] → Prop} {M : Submodule ℂ (complex_coordinate_condition D.n ℂ)}
    (H : ∀ V : polynomial_base D₁.n ℚ_[l], (∀ ω ∈ eval_two_relation_of_algebraic_coefficients D₁.L ℚ, ∀ a, P a → minpoly_eq_of_monic_irreducible _ ω *ᵥ a ∈ V) → ∀ b, b ∈ V)
    (p : ∀ a, P a → e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ (κ ∘ a) ∈ M) (b) : e *ᵥ b ∈ M := by
  have f1 : ∀ x, minpoly_eq_of_monic_irreducible ℂ φ *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) := complex_coordinates_belong_to_neighborhood (V := (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)).comap (minpoly_eq_of_monic_irreducible ℂ φ).mulVecLin) fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, rat_matrix_mul_vec_scalar_extension, ← rational_to_complex_eq_base_change]; exact R.ex_mem_closed_unit_ball (le_linearized_chart (weierstrass_invariants_and_torsion_mem.le ⟨v, rfl⟩))
  have f2 : ∀ b, ∃ x, e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ x = e *ᵥ b := fun b => by
    obtain ⟨a, u, r⟩ := h.exists_theta_mem_mul_with_smul_identity s b
    obtain ⟨x, rfl⟩ := (linear_map_mem_of_span (S := LinearMap.range (minpoly_eq_of_monic_irreducible ℂ φ).mulVecLin)).2 (fun a v => (weierstrass_invariants_and_torsion_mem.ge v).elim fun x q =>
      ⟨exists_homogeneous_polynomial_over_algebra ℂ x, (rat_matrix_mul_vec_scalar_extension φ x).trans ((congrArg _ q).trans (rational_to_complex_eq_base_change a).symm)⟩) u
    exact ⟨x, r⟩
  have map_ring_bifiltration_exp_mul_exp : ∀ x z, exists_integral_commutator_expansion D.L (e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ x) (e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ z) = e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ ad D₁.L ℂ x *ᵥ z := fun x z => by
    rw [(lie_hom_of_commutator.derivation_valuation_bound_mono ℂ).exists_integral_commutator_expansion, h.hom s (s.sub _ (f1 x))]
  obtain ⟨x, r⟩ := f2 b
  refine r ▸ (eq_top_of_invariant_projectors D₁.mem (V := M.comap (e.mulVecLin ∘ₗ (minpoly_eq_of_monic_irreducible ℂ φ).mulVecLin)) fun ε c i d x => ?_).ge (Submodule.mem_top (x := x))
  show e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ ε *ᵥ x ∈ M
  by_cases z : e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ ε *ᵥ x = 0
  · exact z ▸ zero_mem _
  have q : ∀ v, e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ ε *ᵥ v = e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine h.eq_zero_of_fixed_commutator_vanishes s (h.eval_product_coeff_relation _) fun b u => ?_
    obtain ⟨w, r⟩ := h.min (LinearMap.range (e.mulVecLin ∘ₗ (minpoly_eq_of_monic_irreducible ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun a u b ⟨w, r⟩ v => by
      obtain ⟨x, q⟩ := f2 a
      rw [h.arithmeticAction_1 s (s.sub a u) v, ← q, ← r]
      exact ⟨_, ((map_ring_bifiltration_exp_mul_exp _ _).trans (congrArg (e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ ·) (ad_mul_vec_coordinates c x w).symm)).symm⟩) _ ⟨x, rfl⟩ (h.eval_product_coeff_relation _) z b
    rw [← u, ← r]
    refine (map_ring_bifiltration_exp_mul_exp _ _).trans ?_
    rw [mulVecLin_apply, centroid_ad_apply c, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, mulVec_zero, mulVec_zero]
  letI := κ.toAlgebra
  refine complex_coordinates_belong_to_neighborhood (V := M.comap (e.mulVecLin ∘ₗ (minpoly_eq_of_monic_irreducible ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun v => homogeneous_substitution_comp κ v ▸ H (((M.comap (e.mulVecLin ∘ₗ
    (minpoly_eq_of_monic_irreducible ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)).restrictScalars ℚ_[l]).comap ((Algebra.linearMap ℚ_[l] ℂ).compLeft _)) (fun ω w a u =>
      show e *ᵥ minpoly_eq_of_monic_irreducible ℂ φ *ᵥ ε *ᵥ (κ ∘ (minpoly_eq_of_monic_irreducible _ ω *ᵥ a)) ∈ M from ?_) _) x
  obtain ⟨t, r⟩ := exists_scalar_mul_of_range_invariant D₁.mem c i d (special_dimension_map_mem w)
  rw [map_matrix_mul_vec_1, map_minpoly_matrix, mulVec_mulVec _ ε, r, smul_mulVec, mulVec_smul, mulVec_smul, q]
  exact M.smul_mem t (p a u)
end finite_scale_index.E7
