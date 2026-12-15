import P.TrdegOfIndependentCoordinatePolynomial_M40531

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.OrderedFamilyIso
open Matrix TwoPointTestFunction
open L (SurjectiveParabolicLieEndomorphism matrix_to_derivation_polynomial ad_mul_vec_eq_neg_swap mem_cell_iff_scaled_bounds killing_det_ne_zero dot_killing_mul_vec_eq_trace_2 exists_endomorphism_of_transcendence_basis)
open indexed_polynomial_row (map_aeval_eq_zero_of_ker_le scaled_matrix_product_expansion padic_presentation_condition admissible_matrix_sequence)
open polynomial_differentiation_condition_1 (com_124)
section
variable {n m : ℕ} {U : RootCorootAxioms n}
def coordinate_lift_mul_vec (n : ℕ) : complex_coordinate_condition n ℚ →ₗ[ℚ] complex_coordinate_condition n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem linear_map_mem_of_span {P : Submodule ℂ (complex_coordinate_condition n ℂ)} : exists_uniform_bound_of_small_sq_integral U ≤ P ↔ ∀ a ∈ U, coordinate_lift_mul_vec n a ∈ P := Submodule.span_le.trans Set.image_subset_iff
theorem complexify_mul_vec (A : Matrix (Fin m) (Fin n) ℚ) (a : complex_coordinate_condition n ℚ) : com_124 A *ᵥ coordinate_lift_mul_vec n a = coordinate_lift_mul_vec m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem complex_matrix_action_mem_subspace {V : RootCorootAxioms m} {A : Matrix (Fin m) (Fin n) ℚ} (h : ∀ a ∈ U, A *ᵥ a ∈ V) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, com_124 A *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral V :=
  (linear_map_mem_of_span (P := (exists_uniform_bound_of_small_sq_integral V).comap (com_124 A).mulVecLin)).2 fun a u => show com_124 A *ᵥ coordinate_lift_mul_vec n a ∈ exists_uniform_bound_of_small_sq_integral V by
    rw [complexify_mul_vec]
    exact linear_map_mem_of_span.1 le_rfl _ (h a u)
theorem galois_comp_mem_root_set (σ : ℂ ≃+* ℂ) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, σ ∘ x ∈ exists_uniform_bound_of_small_sq_integral U := fun _ h =>
  mem_cell_iff_scaled_bounds.2 fun φ => mem_cell_iff_scaled_bounds.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem adjoint_matrix_mul_vec {L : IntegralLieBracket n} {ε : transform_compatible n ℂ} (h : ε ∈ exists_common_valuation_denominator L ℂ) (a : complex_coordinate_condition n ℂ) : ad L ℂ (ε *ᵥ a) = ε * ad L ℂ a := ext_iff_mulVec.2 fun b => by
  rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← h b, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap a, mulVec_neg]
theorem transpose_mul_eq_mul {L : IntegralLieBracket n} {ε : transform_compatible n ℂ} (h : ε ∈ exists_common_valuation_denominator L ℂ) : εᵀ * scaled_mul_mem_filtration L ℂ = scaled_mul_mem_filtration L ℂ * ε := exists_endomorphism_of_transcendence_basis fun a b => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a εᵀ, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, adjoint_matrix_mul_vec h, adjoint_matrix_mul_vec h, ← mul_assoc, h a]
end
section
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {e : transform_compatible D.n ℂ}
theorem complexified_matrix_mem_lie_space {ω : transform_compatible D.n ℚ} (h : ω ∈ W.matrix_sequence_congruence D) : com_124 ω ∈ exists_common_valuation_denominator D.L ℂ := mem_common_denominator_of_commute fun a => by
  have : (ω * _).map (Rat.castHom ℂ) = (_ * ω).map (Rat.castHom ℂ) := congrArg (·.map (Rat.castHom ℂ)) (h (mixed_monomial_coordinate ℚ a))
  rwa [Matrix.map_mul, Matrix.map_mul, adjoint_integer_base_change, map_integral_matrix] at this
theorem chart_bound_le_of_column_choice {P : Submodule ℂ (complex_coordinate_condition D.n ℂ)} : exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) ≤ P ↔ ∀ ω ∈ W.matrix_sequence_congruence D, ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, com_124 ω *ᵥ a ∈ P :=
  ⟨fun h ω u a m => h (complex_matrix_action_mem_subspace (V := map_aeval_eq_zero_of_ker_le D U) (fun a m => Submodule.subset_span (by exact ⟨ω, u, a, m, rfl⟩)) a m), fun h => linear_map_mem_of_span.2
    ((Submodule.span_le (p := (P.restrictScalars ℚ).comap (coordinate_lift_mul_vec D.n))).2 fun _ ⟨ω, u, a, m, q⟩ =>
      show coordinate_lift_mul_vec D.n _ ∈ P by
        rw [q, ← complexify_mul_vec]
        exact h ω u _ (linear_map_mem_of_span.1 le_rfl a m))⟩
theorem finite_span_of_bounded_images {k : GL (Fin D.n) ℂ} (a : k ∈ G D.L ℂ) (h : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, k.1 *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral U) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), k.1 *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) :=
  (chart_bound_le_of_column_choice (P := (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)).comap k.1.mulVecLin)).2 fun ω u x m => show k.1 *ᵥ com_124 ω *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) by
    rw [mulVec_mulVec, ← (mem_weight_space_iff.1 a).2 _ (complexified_matrix_mem_lie_space u), ← mulVec_mulVec]
    exact chart_bound_le_of_column_choice.1 le_rfl ω u _ (h x m)
theorem exists_nonarchimedean_approximation (h : padic_presentation_condition D U e) : FourierJacobiConditions D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) e := ⟨h.1, h.2.1, fun x => h.2.2.1.2.1 ⟨x, rfl⟩,
  (linear_map_mem_of_span (P := (LinearMap.mulRight ℂ e ∘ₗ LinearMap.mulLeft ℂ e ∘ₗ matrix_to_derivation_polynomial D.L ℂ).eqLocus (LinearMap.mulRight ℂ e ∘ₗ matrix_to_derivation_polynomial D.L ℂ))).2
    fun a m => show e * ad D.L ℂ (coordinate_lift_mul_vec _ a) * e = ad D.L ℂ (coordinate_lift_mul_vec _ a) * e from ext_iff_mulVec.2 fun x => by
      obtain ⟨y, q⟩ := h.2.2.1.2.2 a m _ ⟨x, rfl⟩
      rw [show ad D.L ℂ (coordinate_lift_mul_vec _ a) = com_124 (ad D.L ℚ a) from map_matrix_ad (Rat.castHom ℂ) a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        ← show e *ᵥ y = com_124 (ad D.L ℚ a) *ᵥ e *ᵥ x from q, mulVec_mulVec, h.1]⟩
end
theorem ordered_family_iso_of_conjugate_lattice : hypersurface_field_condition_1 := fun D D' => ⟨0, fun c _ => ⟨(2 * c + 1) ^ D.n * ((Module.finrank ℂ (transform_compatible D.n ℂ)).factorial *
    (Module.finrank ℂ (transform_compatible D'.n ℂ)).factorial), fun i q s τ l hl Γ _ ρ ρ' ϱ exists_independent_descent h => by
  obtain ⟨-, -, -, tendsto_inv_pow_at_top_zero, -, -, N, -, is_term_eval_section⟩ := τ.pl l hl
  intro Γ₁
  have prime_integral_valuation_criterion : ∀ g, (∀ a ∈ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D i.U i.t), (bounded_analytic_chart_of_prime (τ.v l) (ϱ g)).1 *ᵥ a = a) →
      bounded_analytic_chart_of_prime (τ.v l) (ϱ g) ∈ ⨅ a ∈ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D i.U i.t), projection_sum_smul_eq_self a := fun g f =>
    Subgroup.mem_iInf.2 fun a => Subgroup.mem_iInf.2 fun m => mem_iff_fixed.2 (f a m)
  have tor : ∀ (𝔱 : RootCorootAxioms D.n) (R : EquivariantProjection D.L (exists_uniform_bound_of_small_sq_integral 𝔱)) w, R.EvenHeightInequalities i.e → scaled_matrix_product_expansion D i.U i.t ≤ 𝔱 → w ∈ exists_uniform_bound_of_small_sq_integral 𝔱 → (∀ j,
      SquareCornerBounds (τ.v l).toVal (τ.r l) (lo D.L w j) (lo D.L τ.h j) ∧ SquareCornerBounds (τ.v l).toVal (τ.r l) (lo D.L τ.h j) (lo D.L w j)) →
      (∀ g, admissible_matrix_sequence 𝔱 (ρ g)) → Γ₁.index = 1 := fun 𝔱 R w sl le m N f => Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => by
    have a := exists_bounded_integer_kernel_generators h (τ.v l) g
    have t := exists_base_coordinates_of_galois_stable_line h (τ.v l) g (f g)
    refine ⟨⟨⟨a.1, mem_centralizer_pair_iff.2 ?_⟩, prime_integral_valuation_criterion g fun a m => t a (linear_map_mem_of_span.2 (fun a m => linear_map_mem_of_span.1 le_rfl a (le m)) m)⟩,
      valuation_specialization_of_integral_generator tendsto_inv_pow_at_top_zero.le N a (mem_iff_fixed.2 (t w m))⟩
    rintro _ ⟨σ, rfl⟩
    refine commute_local_parameter_pow R (fun x u => ?_) (mem_weight_space_iff.1 a.1).1 t
    rw [← equiv_comp_symm_coordinates σ x, ad_map_automorphism, adjoint_orbit_approximation_mul, adjoint_orbit_approximation_mul, sl.1 _ (galois_comp_mem_root_set _ _ u)])
  have one : Γ₁.index = 1 → Γ₁.index ≠ 0 ∧ Γ₁.index ≤ (2 * c + 1) ^ D.n * ((Module.finrank ℂ (transform_compatible D.n ℂ)).factorial *
      (Module.finrank ℂ (transform_compatible D'.n ℂ)).factorial) := fun e => by
    rw [e]
    exact ⟨one_ne_zero, Nat.succ_le_of_lt (by positivity)⟩
  obtain ⟨mul_ad_eq_zero_of_weights, le', zero_free_polydisc_iff_ring_bifiltration, sl, sl', -⟩ := s.mul_ad_eq_zero_of_weights
  obtain f | f | ⟨rep, f⟩ := exists_independent_descent.2
  · exact one (tor _ s.R τ.h sl mul_ad_eq_zero_of_weights.mu.2.2.2.2.2 τ.sum_vanishes_iff_on_uniqueness_sets.mem.1 (fun _ => ⟨mab_100 tendsto_inv_pow_at_top_zero.le _, mab_100 tendsto_inv_pow_at_top_zero.le _⟩) f)
  · exact one (tor _ s.R' τ.hw sl' le' τ.sum_vanishes_iff_on_uniqueness_sets.w.1 N f)
  obtain ⟨h_loc_11591, h'⟩ := ex l rep
  have exists_ring_maps_with_nilpotent_images := s.hy.2.2.1
  have d : (scaled_mul_mem_filtration D.L ℂ).det ≠ 0 := killing_det_ne_zero D.mem
  have coeff_add_2 := fun g => operator_relations_of_anticommutation h (τ.v l) g (f g).1
  have transcendence_basis_specialization_step := fun g => transcendence_basis_specialization_step h (τ.v l) g h' (f g).2.2
  have ca' : ∀ g, ∀ a ∈ exists_uniform_bound_of_small_sq_integral i.U', (bounded_analytic_chart_of_prime (τ.v l) (h_loc_11591 g)).1 *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral i.U' := fun g =>
    (linear_map_mem_of_span (P := (exists_uniform_bound_of_small_sq_integral i.U').comap (bounded_analytic_chart_of_prime (τ.v l) (h_loc_11591 g)).1.mulVecLin)).2 fun a m => by
      obtain ⟨b, u, rfl⟩ := exists_ring_maps_with_nilpotent_images.iso.1.ge m
      have u' := linear_map_mem_of_span.1 le_rfl b u
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, ← complexify_mul_vec, transcendence_basis_specialization_step g _ u']
      exact complex_matrix_action_mem_subspace (fun a m => exists_ring_maps_with_nilpotent_images.iso.1.le ⟨a, m, rfl⟩) _ (coeff_add_2 g _ u')
  obtain ⟨A, exists_preimage_of_mem_degree_zero, A1, A2⟩ := trace_span_of_paired_scalars d ((Units.coeHom _).comp ((bounded_analytic_chart_of_prime (τ.v l)).comp ϱ)) (fun g => (mem_weight_space_iff.1 (exists_bounded_integer_kernel_generators h _ g).1).1)
    fun g => finite_span_of_bounded_images (exists_bounded_integer_kernel_generators h _ g).1 (coeff_add_2 g)
  obtain ⟨B, constantZero_1, vector_submodule_of_matrix, differential_field_condition_11⟩ := trace_span_of_paired_scalars (killing_det_ne_zero D'.mem) ((Units.coeHom _).comp ((bounded_analytic_chart_of_prime (τ.v l)).comp h_loc_11591)) (fun g => (mem_weight_space_iff.1 (exists_bounded_integer_kernel_generators h' _ g).1).1)
    fun g => finite_span_of_bounded_images (exists_bounded_integer_kernel_generators h' _ g).1 (ca' g)
  have mul_idempotent_both := finite_evaluation_of_fourier_jacobi zero_free_polydisc_iff_ring_bifiltration.1 (exists_nonarchimedean_approximation exists_ring_maps_with_nilpotent_images.fac.1)
  have ce : ∀ g ∈ A, i.e * (bounded_analytic_chart_of_prime (τ.v l) (ϱ g)).1 = (bounded_analytic_chart_of_prime (τ.v l) (ϱ g)).1 * i.e := fun g m => A2 g m _ mul_idempotent_both
  have h_mem_2274 : ∀ g ∈ B, i.e' * (bounded_analytic_chart_of_prime (τ.v l) (h_loc_11591 g)).1 = (bounded_analytic_chart_of_prime (τ.v l) (h_loc_11591 g)).1 * i.e' := fun g m =>
    differential_field_condition_11 g m _ (finite_evaluation_of_fourier_jacobi zero_free_polydisc_iff_ring_bifiltration.2.1 (exists_nonarchimedean_approximation exists_ring_maps_with_nilpotent_images.fac.2))
  have eval_product_coeff_relation : i.ψ * s.ε = i.ψ := by
    rw [← exists_ring_maps_with_nilpotent_images.psi.1, Matrix.mul_assoc, swap d zero_free_polydisc_iff_ring_bifiltration.1.2.1 (transpose_mul_eq_mul mul_ad_eq_zero_of_weights.fa.2.2.1) mul_ad_eq_zero_of_weights.fa.2.1]
  have eq : ∀ g ∈ A ⊓ B, ∀ y, i.ψ *ᵥ (bounded_analytic_chart_of_prime (τ.v l) (ϱ g)).1 *ᵥ y = (bounded_analytic_chart_of_prime (τ.v l) (h_loc_11591 g)).1 *ᵥ i.ψ *ᵥ y := fun g m y => by
    have := (chart_bound_le_of_column_choice (P := (i.ψ.mulVecLin ∘ₗ (bounded_analytic_chart_of_prime (τ.v l) (ϱ g)).1.mulVecLin).eqLocus
      ((bounded_analytic_chart_of_prime (τ.v l) (h_loc_11591 g)).1.mulVecLin ∘ₗ i.ψ.mulVecLin))).2 (fun ω u a v => ?_) (mul_idempotent_both.1.2.2.1 y)
    · replace this : i.ψ *ᵥ (bounded_analytic_chart_of_prime (τ.v l) (ϱ g)).1 *ᵥ i.e *ᵥ y = (bounded_analytic_chart_of_prime (τ.v l) (h_loc_11591 g)).1 *ᵥ i.ψ *ᵥ i.e *ᵥ y := this
      rwa [mulVec_mulVec y, ← ce g m.1, ← mulVec_mulVec, mulVec_mulVec _ i.ψ i.e, mulVec_mulVec _ i.ψ i.e, exists_ring_maps_with_nilpotent_images.psi.1] at this
    · obtain ⟨z, hz⟩ := mul_ad_eq_zero_of_weights.fa.2.2.2 _ (complexified_matrix_mem_lie_space u)
      have k : ∀ b, i.ψ *ᵥ com_124 ω *ᵥ b = z • i.ψ *ᵥ b := fun b => by
        rw [mulVec_mulVec, ← eval_product_coeff_relation, Matrix.mul_assoc, hz, Matrix.mul_smul, smul_mulVec]
      show i.ψ *ᵥ (bounded_analytic_chart_of_prime (τ.v l) (ϱ g)).1 *ᵥ com_124 ω *ᵥ a = (bounded_analytic_chart_of_prime (τ.v l) (h_loc_11591 g)).1 *ᵥ i.ψ *ᵥ com_124 ω *ᵥ a
      rw [mulVec_mulVec a, ← (mem_weight_space_iff.1 (exists_bounded_integer_kernel_generators h _ g).1).2 _ (complexified_matrix_mem_lie_space u), ← mulVec_mulVec, k, k, mulVec_smul, exists_ring_maps_with_nilpotent_images.psi.2 _ (coeff_add_2 g a v),
        exists_ring_maps_with_nilpotent_images.psi.2 a v, ← transcendence_basis_specialization_step g a v, mulVec_mulVec _ i.e', h_mem_2274 g m.2, ← mulVec_mulVec]
  obtain ⟨field_absolute_value, sublattice_degree_inequalities⟩ := is_term_eval_section ((A ⊓ B).map ((bounded_analytic_chart_of_prime (τ.v l)).comp ϱ)) ⟨by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨exists_bounded_integer_kernel_generators h _ g, mem_centralizer_pair_iff.2 fun z u => u ▸ ce g m.1⟩, by
    rintro _ ⟨g, m, rfl⟩ y r b j
    have := (int h' (τ.v l) g).exi_110 b one_pos.le (((τ.v l).ν.nonneg _).trans (b j)) j
    rwa [one_mul, ← eq g m] at this⟩
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right] at field_absolute_value sublattice_degree_inequalities
  have exists_monic_division_degree_bound := Subgroup.index_dvd_of_le (K := Γ₁) (H := (preserves_product_and_polynomial D.L (τ.v l).toVal τ.h (τ.r l)).comap ((bounded_analytic_chart_of_prime (τ.v l)).comp ϱ) ⊓ (A ⊓ B))
    fun g m => ⟨⟨⟨(exists_bounded_integer_kernel_generators h _ g).1, mem_centralizer_pair_iff.2 (by
      rintro _ ⟨σ, rfl⟩
      exact A2 g m.2.1 _ (mul_idempotent_both.map σ galois_comp_mem_root_set))⟩, prime_integral_valuation_criterion g (exists_base_coordinates_of_galois_stable_line h _ g (f g).2.1)⟩, m.1⟩
  rw [← Subgroup.relIndex_mul_index inf_le_right] at exists_monic_division_degree_bound
  have ne := mul_ne_zero field_absolute_value (Subgroup.index_inf_ne_zero exists_preimage_of_mem_degree_zero constantZero_1)
  exact ⟨ne_zero_of_dvd_ne_zero ne exists_monic_division_degree_bound, (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) exists_monic_division_degree_bound).trans
    (Nat.mul_le_mul sublattice_degree_inequalities (Subgroup.index_inf_le.trans (Nat.mul_le_mul A1 vector_submodule_of_matrix)))⟩⟩⟩
end finite_scale_index.finitary_prime_condition.OrderedFamilyIso
