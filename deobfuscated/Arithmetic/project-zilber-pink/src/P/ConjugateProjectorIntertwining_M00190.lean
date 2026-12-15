import P.ExistsBoundedAnnihilatorOfAeval_M73849

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization.S
open Matrix Complex finite_scale_index.L finite_scale_index.LT.M
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence BoundedCentralizerWitness)
open polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120)
open LT.A (InvariantTensorStabilizer PadicComplexValuation)
open Top.U (exists_homogeneous_polynomial_over_algebra minpoly_eq_of_monic_irreducible)
variable {D : IsHypersurfacePresentation} {J : complex_coordinate_condition D.n ℝ} {E : BoundedLieFiltration} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : InvariantTensorStabilizer → ι → ℤ}
  {𝔪 : Submodule ℂ (InvolutionPreservingRepresentation ι)} {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ}
  {z : transform_compatible m ℝ} {n : InvariantTensorStabilizer → ℤ} {K : NormalLevelSubgroup E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : InvariantTensorStabilizer → InvolutionPreservingRepresentation ι} {c : transform_compatible m ℂ}

theorem weighted_derivative_compl (U : Finset ι) : weighted_derivative_sequence Uᶜ = 1 - weighted_derivative_sequence U := by
  rw [weighted_derivative_sequence, weighted_derivative_sequence, ← diagonal_one, diagonal_sub]; congr; funext p; by_cases d : p ∈ U <;> simp [d]
theorem rank_weighted_sequence (U : Finset ι) : (weighted_derivative_sequence U).rank = U.card := by
  classical
  rw [weighted_derivative_sequence, rank_diagonal]; simp
theorem rank_lie_comparison (σ : InvariantTensorStabilizer) (Y : InvolutionPreservingRepresentation ι) : (lie_comparison_of_root_relations σ Y).rank = Y.rank := rank_map_eq_of_equivariance σ.toRingHom Y
theorem conjugate_projector_intertwining (k : PrimeAdicLiftingHypotheses J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {G G' : InvolutionPreservingRepresentation ι} (i : G * G' = 1) {U : Finset ι} {t e} {g : transform_compatible D.n ℝ}
    {A : transform_compatible m ℝ} (b : ∀ x, ρ (com_124 t *ᵥ x) * (G * valuation_bound_weighted_family U * G') = G * valuation_bound_weighted_family U * G' * ρ x) (r : derivation_order_submodule β (G * weighted_derivative_sequence U * G') e)
    (o : g * bifiltration_and_deriv_compatibility_of_over t = bifiltration_and_deriv_compatibility_of_over t * g ∧ IsUnit A ∧ A * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * A ∧ ∀ j, A * bifiltration_and_deriv_compatibility_of_over (ϱ j) = (∑ l, g l j • bifiltration_and_deriv_compatibility_of_over (ϱ l)) * A) :
    ∃ X X', Q β X (exists_nonzero_twisted_power_sum A) ∧ Q β X' (exists_nonzero_twisted_power_sum A⁻¹) ∧ ∀ σ, X' σ * X σ = 1 ∧ ∃ V, (V = U ∨ (V = Uᶜ ∧ V.card = U.card)) ∧
      X σ * lie_comparison_of_root_relations σ (G * weighted_derivative_sequence U * G') = lie_comparison_of_root_relations σ (G * weighted_derivative_sequence V * G') * X σ ∧ lie_comparison_of_root_relations σ (G * weighted_derivative_sequence U * G') * X' σ = X' σ * lie_comparison_of_root_relations σ (G * weighted_derivative_sequence V * G') := by
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := o
  have i' := mul_eq_one_comm.1 i
  have u := congrArg exists_nonzero_twisted_power_sum (nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 ist_100))
  replace def_101 := congrArg exists_nonzero_twisted_power_sum def_101
  replace matrix_criterion_of_valuation_reduction := congrArg exists_nonzero_twisted_power_sum matrix_criterion_of_valuation_reduction
  simp only [map_mul, map_one, transform_eq_complexification] at u def_101 matrix_criterion_of_valuation_reduction
  have u' := mul_eq_one_comm.1 u
  have v : ∀ x, exists_nonzero_twisted_power_sum A * eval_comp_const ϱ x = eval_comp_const ϱ (exists_nonzero_twisted_power_sum g *ᵥ x) * exists_nonzero_twisted_power_sum A := fun x => by
    have := fun j => congrArg exists_nonzero_twisted_power_sum (parameter_product_le_1 j)
    simp only [map_mul, transform_eq_complexification, prescribed_exponents_sum fun l => g l _] at this
    simp only [eval_comp_const, Finset.mul_sum, mul_smul_comm, this, ← smul_mul_assoc, ← Finset.sum_mul, Finset.smul_sum, smul_smul, mulVec,
      dotProduct, Finset.sum_smul, mul_comm (x _)]
    rw [Finset.sum_comm]; rfl
  generalize exists_nonzero_twisted_power_sum A⁻¹ = B', exists_nonzero_twisted_power_sum A = B at u u' v matrix_criterion_of_valuation_reduction
  obtain ⟨X, q⟩ := k.cartier_operator_of_perfect_field matrix_criterion_of_valuation_reduction
  obtain ⟨X', q'⟩ := k.cartier_operator_of_perfect_field (c := B') (by linear_combination (norm := noncomm_ring) u * com_124 a * B' - B' * com_124 a * u' - B' * matrix_criterion_of_valuation_reduction * B')
  have w : G * valuation_bound_weighted_family U * G' = 1 - (G * weighted_derivative_sequence U * G' + G * weighted_derivative_sequence U * G') := by 
    rw [restriction_eq_signed_diagonal, mul_sub, sub_mul, mul_one, i, mul_add, add_mul]
  have pp : ∀ σ, lie_comparison_of_root_relations σ (G * weighted_derivative_sequence U * G') * lie_comparison_of_root_relations σ (G * weighted_derivative_sequence U * G') = lie_comparison_of_root_relations σ (G * weighted_derivative_sequence U * G') := fun σ => by
    rw [← map_mul, mul_assoc, ← mul_assoc G', ← mul_assoc G', i', one_mul, ← mul_assoc, mul_assoc G, weighted_derivative_idempotent]
  have matrix_intertwines_complexification : Q β (fun σ => lie_comparison_of_root_relations σ (G * weighted_derivative_sequence U * G')) (com_124 e) := Q.exists_intermediate_field_with_indep_generators r
  have definable_chart_fiber_condition := Q.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis (matrix_intertwines_complexification.add matrix_intertwines_complexification)
  have t2 := k.f.ext (definable_chart_fiber_condition.mul definable_chart_fiber_condition) .tendsto_of_flat_valuation_transfer fun σ => by linear_combination (norm := noncomm_ring) pp σ + pp σ + pp σ + pp σ
  have exists_nonarchimedean_product_approximation := fun x => k.f.ext ((k.exists_positive_trace_ratio (com_124 t *ᵥ x)).mul definable_chart_fiber_condition) (definable_chart_fiber_condition.mul (k.exists_positive_trace_ratio x)) fun σ => by
    have := congrArg (lie_comparison_of_root_relations σ) (b (σ.symm ∘ x))
    rwa [w, map_mul, map_mul, map_sub, map_add, map_one, ← automorphism_mul_vec_rational] at this
  generalize 1 - (com_124 e + com_124 e) = T at definable_chart_fiber_condition t2 exists_nonarchimedean_product_approximation
  refine ⟨X, X', q, q', fun σ => ?_⟩
  have y := k.f.inj (q'.mul q) .tendsto_of_flat_valuation_transfer u σ
  obtain ⟨l, hl⟩ := k.exists_scalar_matrix (((definable_chart_fiber_condition.mul q').mul definable_chart_fiber_condition).mul q) (fun x => by
    have := exists_nonarchimedean_product_approximation (exists_nonzero_twisted_power_sum g *ᵥ x)
    rw [mulVec_mulVec, ← def_101, ← mulVec_mulVec] at this
    have s : B' * eval_comp_const ϱ (exists_nonzero_twisted_power_sum g *ᵥ com_124 t *ᵥ x) = eval_comp_const ϱ (com_124 t *ᵥ x) * B' := by
      linear_combination (norm := noncomm_ring) u * eval_comp_const ϱ (com_124 t *ᵥ x) * B' - B' * eval_comp_const ϱ (exists_nonzero_twisted_power_sum g *ᵥ com_124 t *ᵥ x) * u' - B' * v _ * B'
    have s' : T * eval_comp_const ϱ (com_124 t *ᵥ x) = eval_comp_const ϱ x * T := by
      linear_combination (norm := noncomm_ring) T * exists_nonarchimedean_product_approximation x * T + t2 * eval_comp_const ϱ x * T - T * eval_comp_const ϱ (com_124 t *ᵥ x) * t2
    linear_combination (norm := noncomm_ring) T * B' * T * v x - T * B' * this * B + T * s * T * B + s' * B' * T * B) σ
  obtain ⟨P, rfl | rfl, p1, p2⟩ := pm (pp σ) y hl
  · exact ⟨y, U, .inl rfl, p2⟩
  have s : lie_comparison_of_root_relations σ (G * weighted_derivative_sequence Uᶜ * G') = 1 - lie_comparison_of_root_relations σ (G * weighted_derivative_sequence U * G') := by rw [weighted_derivative_compl, mul_sub, sub_mul, mul_one, i, map_sub, map_one]
  have d : ∀ V : Finset ι, (lie_comparison_of_root_relations σ (G * weighted_derivative_sequence V * G')).trace = V.card := fun V => by
    rw [trace_galois_action, trace_mul_cycle, i', one_mul]; simp [weighted_derivative_sequence]
  rw [← s] at p1 p2
  exact ⟨y, Uᶜ, .inr ⟨rfl, Nat.cast_injective (R := ℂ) (by rw [← d, ← d, p1])⟩, p2⟩
theorem gen : product_locus_dimension_bound_1 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M U G G' t e o cr exists_preimage_of_mem_degree_zero A1 tendsto_inv_pow_at_top_zero r1 => by
  classical
  obtain ⟨K, γ, α, δ, k⟩ := exists_adic_lifting_threshold M
  have cm := M.sum_mul_vec_smul.1.mem.2.1
  have := cm.1
  have := index_nonempty_2 M.sum_mul_vec_smul.1
  have i := o.inv.1
  have bounded_relation_complexity_comp : ∀ {Y Y' : InvolutionPreservingRepresentation ι}, Y * Y' = 1 → Y.det ≠ 0 ∧ Y'.det ≠ 0 := fun e =>
    mul_ne_zero_iff.1 (by rw [← det_mul, e, det_one]; exact one_ne_zero)
  replace tendsto_inv_pow_at_top_zero : derivation_order_submodule β (1 * weighted_derivative_sequence (U 0) * 1) (e 0) := by rwa [one_mul, mul_one]
  replace r1 : derivation_order_submodule β (G * weighted_derivative_sequence (U 1) * G') (e 1) := by
    rw [derivation_order_submodule, Matrix.mul_assoc, Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
  have q0 : Q β (fun σ => lie_comparison_of_root_relations σ (1 * weighted_derivative_sequence (U 0) * 1)) (com_124 (e 0)) := Q.exists_intermediate_field_with_indep_generators tendsto_inv_pow_at_top_zero
  have bracket_quadratic_form_le : Q β (fun σ => lie_comparison_of_root_relations σ (G * weighted_derivative_sequence (U 1) * G')) (com_124 (e 1)) := Q.exists_intermediate_field_with_indep_generators r1
  have c : ∀ σ V₀ V₁, (V₀ = U 0 ∨ (V₀ = (U 0)ᶜ ∧ V₀.card = (U 0).card)) → (V₁ = U 1 ∨ (V₁ = (U 1)ᶜ ∧ V₁.card = (U 1).card)) →
      (lie_comparison_of_root_relations σ (1 * weighted_derivative_sequence (U 0) * 1)).rank ≤ (lie_comparison_of_root_relations σ (G * weighted_derivative_sequence V₁ * G') * lie_comparison_of_root_relations σ (1 * weighted_derivative_sequence V₀ * 1)).rank + 1 := fun σ V₀ V₁ u v => by
    rw [← map_mul, rank_lie_comparison, rank_lie_comparison, one_mul, one_mul, mul_one, mul_one, rank_weighted_sequence, mul_assoc G, mul_assoc G,
      rank_mul_eq_right_of_det_ne_zero _ _ (bounded_relation_complexity_comp i).1]
    exact cr.2 ![V₀, V₁] (Fin.forall_fin_two.2 ⟨u, v⟩)
  have aeval_eq_zero_iff_of_prime_relation : ∀ c : transform_compatible m ℚ, c.rank = (com_124 c).rank := fun c => (rank_map_eq_of_equivariance (Rat.castHom ℂ) c).symm
  have rr : ∀ c : transform_compatible m ℝ, c.rank = (exists_nonzero_twisted_power_sum c).rank := fun c => (rank_map_eq_of_equivariance ofRealHom c).symm
  obtain ⟨p, (qp : Q β _ (exists_nonzero_twisted_power_sum p))⟩ := k.f.exists_real_matrix_of_conjugation (X := fun σ => (if PadicComplexValuation E σ (.refl ℂ) then 1 else 0 : ℂ) • 1) (fun σ τ d => by
    simp only [show PadicComplexValuation E σ (.refl ℂ) ↔ PadicComplexValuation E τ (.refl ℂ) from forall₃_congr fun x u _ => by rw [d x u]]) fun σ => by
    simp only [show PadicComplexValuation E (disjoint_average_norm_dist_bounds σ) (.refl ℂ) ↔ PadicComplexValuation E σ (.refl ℂ) from forall₃_congr fun x u v => by
      rw [show disjoint_average_norm_dist_bounds σ x = σ x from (cm.2.2 σ x u).2.symm.trans (congrArg σ v)], map_star_smul_one, apply_ite star, star_one, star_zero]
  obtain ⟨f, hf⟩ := k.f.map_pow_and_aeval_of_map_mul_right k.pr k.skew_adjoint_of_hermitian_contraction qp fun t => ⟨_, rfl⟩
  refine ⟨⟨?_, ?_⟩, p, bounded_generated_family_transfer (p := f) (hf.trans (congrArg (f.aeval ·) (transform_eq_complexification a).symm)), fun d => ?_, matrix_eq_of_twisted_sums ((map_mul exists_nonzero_twisted_power_sum _ _).trans
    (k.f.ext (qp.mul qp) qp fun σ => by split_ifs <;> simp)), fun g A b => ?_⟩
  · simp only [aeval_eq_zero_iff_of_prime_relation, k.f.finrank_add_one_of_cyclic_ker q0, k.f.finrank_add_one_of_cyclic_ker bracket_quadratic_form_le, rank_lie_comparison, one_mul, mul_one, rank_mul_eq_left_of_det_ne_zero _ _ (bounded_relation_complexity_comp i).2,
      rank_mul_eq_right_of_det_ne_zero _ _ (bounded_relation_complexity_comp i).1, rank_weighted_sequence, cr.1]
  · rw [aeval_eq_zero_iff_of_prime_relation, aeval_eq_zero_iff_of_prime_relation, of_real_matrix_mul_1, k.f.finrank_add_one_of_cyclic_ker q0, k.f.finrank_add_one_of_cyclic_ker (bracket_quadratic_form_le.mul q0)]
    refine (Finset.sum_le_sum fun t _ => c _ _ _ (.inl rfl) (.inl rfl)).trans ?_
    rw [Finset.sum_add_distrib]
    simpa using (k.f.annihilator_extension k.al.1 k.pr k.skew_adjoint_of_hermitian_contraction).2
  · simpa [PadicComplexValuation] using k.f.inj qp .exists_bounded_local_ideal_expansion (d ▸ map_zero exists_nonzero_twisted_power_sum) (.refl ℂ)
  obtain ⟨first_variable_not_mem_ideal, h_arg_6048, a0, -, exi_122⟩ := conjugate_projector_intertwining k (mul_one 1) (fun x => by rw [one_mul, mul_one]; exact exists_preimage_of_mem_degree_zero x) tendsto_inv_pow_at_top_zero (b 0).2
  obtain ⟨exists_minor_with_bounded_coordinates_1, h_arg_10303, -, a1, evr_100⟩ := conjugate_projector_intertwining k i (fun x => by
    have : G' * (ρ (com_124 (t 1) *ᵥ x) * G) * valuation_bound_weighted_family (U 1) = valuation_bound_weighted_family (U 1) * (G' * (ρ x * G)) := A1 x
    linear_combination (norm := noncomm_ring) G * this * G' - i * ρ (com_124 (t 1) *ᵥ x) * G * valuation_bound_weighted_family (U 1) * G' +
      G * valuation_bound_weighted_family (U 1) * G' * ρ x * i) r1 (b 1).2
  obtain ⟨t₀, u₀⟩ := K.local_orbit_comparison (.refl ℂ)
  obtain ⟨t₁, u₁⟩ := K.local_orbit_comparison starRingAut
  simp only [rr, map_mul, transform_eq_complexification]
  rw [k.f.finrank_add_one_of_cyclic_ker (q0.mul qp), k.f.finrank_add_one_of_cyclic_ker ((((bracket_quadratic_form_le.mul a1).mul a0).mul q0).mul qp)]
  refine (Finset.sum_le_sum (g := fun t => _ + if PadicComplexValuation E (K.s t) (.refl ℂ) then 1 else 0) fun t _ => ?_).trans
    (Finset.sum_add_distrib.le.trans (Nat.add_le_add_left ?_ _))
  · split_ifs
    · obtain ⟨frame_residual, V₀, v0, wei_121, -⟩ := exi_122 (K.s t)
      obtain ⟨mixed_anticommutator_eq_scaled_delta, V₁, v1, -, tez_100⟩ := evr_100 (K.s t)
      rw [one_smul, mul_one (lie_comparison_of_root_relations _ _), mul_one (_ * lie_comparison_of_root_relations _ _), tez_100, mul_assoc _ (first_variable_not_mem_ideal _), wei_121, ← mul_assoc _ _ (first_variable_not_mem_ideal _),
        rank_mul_eq_left_of_det_ne_zero _ _ (bounded_relation_complexity_comp frame_residual).2, mul_assoc (h_arg_10303 _), rank_mul_eq_right_of_det_ne_zero _ _ (bounded_relation_complexity_comp mixed_anticommutator_eq_scaled_delta).1]
      exact c _ _ _ v0 v1
    · simp
  · rw [← Finset.card_filter]
    refine (Finset.card_le_card fun t d => ?_).trans (Finset.card_le_two (a := t₀) (b := t₁))
    exact Finset.mem_insert.2 (((Finset.mem_filter.1 d).2.symm.exists_rescaled_parameter_bounds cm).imp (fun y => NormalLevelSubgroup.paired_splitting_comparison fun x v => (y x v).trans (u₀ x v))
      fun y => Finset.mem_singleton.2 (NormalLevelSubgroup.paired_splitting_comparison fun x v => (y x v).trans (u₁ x v)))
end finite_scale_index.bounded_affine_hypersurface_realization.S
