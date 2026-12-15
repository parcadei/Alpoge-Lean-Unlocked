import P.ExistsUniversalSupportPolynomial_M09018

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)

theorem uniform_bounds_of_certificates {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q : ℕ} {s : AbelianUniformizationData_1 i c q} (τ : LocalModelCompatibility s) :
    ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).DirectSumDecomposition ρ → characters_agree_on_domain (s.L ⊓ i.F) ρ (.refl ℂ) → characters_agree_on_domain s.L ρ (.refl ℂ) := by
  intro l m ρ bounded_polynomial_projection integral_projection_criterion z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ bounded_polynomial_projection) (map_eq_of_agree_on_coordinates s.fl.2.2.1 integral_projection_criterion) (map_eq_of_agree_on_coordinates s.fl.2.2.2.2.1 integral_projection_criterion)
    fun x => ⟨fun h => by simpa [Function.comp_def] using mul_vec_mem_of_span ρ.symm h, mul_vec_mem_of_span ρ⟩
  obtain ⟨j, exists_theta_ne_zero⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.definable_coordinate_bounds.1.transfer_invariant_valuation_predicate c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have analytic_action_of_algebraic_data : star z ∈ s.L := (s.definable_coordinate_bounds.1.pt.2.2.2.2 starRingAut z hz).1
  have re (y) (m : y ∈ s.L) (e : star y = y) : ρ y = y := integral_projection_criterion y ⟨m, s.fl.2.1 y m e⟩
  have h1 := re _ (add_mem hz analytic_action_of_algebraic_data) (by rw [star_add, star_star, add_comm])
  have h2 := re _ (mul_mem (sub_mem hz analytic_action_of_algebraic_data) (mem j)) (by rw [star_mul', st, star_sub, star_star]; ring)
  rw [map_mul, k, mul_left_inj' exists_theta_ne_zero, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

theorem analytic_pullback_of_unit_mul (hE : intermediate_field_matrix_condition_4) : polynomial_method_condition_1 := by
  refine fun c₁ => ⟨3, fun D D' D₁ i c q q₁ s τ b δ w δ₀ exists_monic_division_degree_bound hc distinguished_exponent_value h_loc_20604 co l m β hβ => ?_⟩
  have sp := uniform_bounds_of_certificates τ l m
  refine ⟨fun ρ d g => sp ρ d fun z m => g z m.2, ?_⟩
  obtain ⟨nd, a0, -⟩ := τ.pl l m
  generalize τ.v l = v at sp
  have T := τ.sum_vanishes_iff_on_uniqueness_sets.ty
  have M := τ.sum_vanishes_iff_on_uniqueness_sets.mem
  have K := s.mul_ad_eq_zero_of_weights.1
  have hε := K.fa.2.2.1
  have q0 := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  have pd := s.pd v.toVal (by
    rw [← Nat.cast_mul, ← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 nd))
  have ev {y} (h : i.e *ᵥ y = y) : s.ε *ᵥ y = y := by rw [← h, mulVec_mulVec, K.fa.2.1]
  have ex : s.ε *ᵥ τ.x = τ.x := M.2.2.2.2.elim (fun h => by
    rw [eq_add_of_sub_eq h]; simp only [mulVec_add, mulVec_sub, mulVec_mulVec, K.fa.2.1, K.mu.2.1]) ev
  obtain ⟨e₁, t⟩ : ∃ e₁, OrthogonalParitySystem b v e₁ := conjugate_product_vanishes b b.sec_103.2.2.1 b.rat.2.1
  obtain ⟨e, r, he⟩ := conjugate_product_vanishes b (v := v) (A₀ := i.e * b.J') (by rw [← Matrix.mul_assoc, K.fa.2.1])
    (matrix_condition_mul_3 (fun x y => (s.fl.2.2.1 x y).2) b.rat.2.1)
  replace he := t.projection_fixed_iff.2 he
  replace r : CanonicalAnticommutationRelations b v e i.e := r
  have affine_lie_morphism_of_torsion_fixed {y₀} (p : s.ε *ᵥ y₀ = y₀) (g : ∀ j, y₀ j ∈ s.L) : ∃ y, exists_rational_intertwiner_of_weight_vanishing b v y = y₀ ∧ e₁ *ᵥ y = y :=
    (exists_padic_lift_of_invariant b p fun ρ d a => funext fun j => sp ρ d (fun z m => a z m.2) _ (g j)).imp fun y h => ⟨h.1, t.jacobian_mul_vec_eq_zero_of_not_eval.2 h.2⟩
  have sum_mul_vec_smul {y} (h : y ∈ Set.range s.R.z) (j) : y j ∈ s.L := by obtain ⟨k, rfl⟩ := h; exact (s.definable_coordinate_bounds.1.pr k).2.2.2.1 j
  obtain ⟨st, hL⟩ := s.definable_coordinate_bounds.1.transfer_invariant_valuation_predicate c _ M.1 T.conjugate_matrix_action_bound.1
  obtain ⟨h, h1, h2⟩ := affine_lie_morphism_of_torsion_fixed (ev T.mem.1) hL
  obtain ⟨x, x1, deformed_anticommutator⟩ := affine_lie_morphism_of_torsion_fixed ex (s.definable_coordinate_bounds.1.transfer_invariant_valuation_predicate 2 _ M.2.1 T.conjugate_matrix_action_bound.2.1).2
  obtain ⟨E, decode_assignment, E2⟩ := affine_lie_morphism_of_torsion_fixed (ev T.mem.2.1) (sum_mul_vec_smul M.2.2.1)
  obtain ⟨E', constraint_indicator_product, joint_observable_filtration⟩ := affine_lie_morphism_of_torsion_fixed (ev T.mem.2.2.1) (sum_mul_vec_smul M.2.2.2.1)
  obtain ⟨h', H⟩ := lift b (v := v) (s.L ⊓ i.F) (fun σ => ¬ power_series_evaluation_condition v i.F σ ∧ power_series_evaluation_condition v (s.L ⊓ i.F) σ) inf_le_right s.fl.2.2.2.1
    (fun _ _ g => and_congr (evaluation_iff_of_agree g).not (evaluation_iff_of_agree fun z m => g z m.2)) (fun _ _ d => and_congr (evaluation_comp_iff d).not (evaluation_comp_iff d))
    (fun _ => And.right) (ev T.mem.1) fun ρ d a => funext fun j => sp ρ d a _ (hL j)
  have j' : RationalAndLocalMatrixData b v h' τ.h (s.L ⊓ i.F) := fun σ => (em _).symm.imp (H σ).2 fun a =>
    a.2.imp fun ρ p => ⟨p.1, p.2, (H σ).1 a ρ p.1 p.2⟩
  have j : RationalAndLocalMatrixData b v h τ.h (s.L ⊓ i.F) := h1 ▸ t.exists_alg_equiv_of_fixed_values h2 inf_le_right
  have Y := t.lie_projection_bound_mono hε (c' := c₁) (h := h) (x := x) (E := E) (E' := E') (by rwa [h1, x1, decode_assignment, constraint_indicator_product]) (by omega) r K.fa.2.1 he h2 deformed_anticommutator E2 joint_observable_filtration
  obtain ⟨t₀, t1, t2, matrix_submodule_bound_combined⟩ := tor Y.conjugate_matrix_action_bound.2.1 (pow_ne_zero (τ.a l) (Nat.cast_ne_zero.2 l.2.ne_zero : ((l.1 : ℕ) : ℚ_[l]) ≠ 0))
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have evr_100 : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ l1
  have def_100 {z : ℝ} (h : z ≤ l.1 ^ q₁.factorization l * (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l)) : z ≤ l.1 ^ β := by
    rw [← pow_add, ← pow_add] at h; exact h.trans (pow_le_pow_right₀ l1 (by omega))
  have normalized_inverse_data_of_eval : (v.ν q)⁻¹ ≤ l.1 ^ q₁.factorization l := by
    rw [← map_natCast v.κ, v.nm, ← quadratic_forms_eq_sum_embeddings q0, ← Int.cast_natCast q]
    exact (padic_inv_norm_le_of_dvd (Int.natCast_dvd_natCast.2 ((mul_assoc q _ _ ▸ dvd_mul_right q _).trans exists_monic_division_degree_bound)) q0).2
  have derivation_pairing {a c'} (p : a ∈ exists_uniform_bound_of_small_sq_integral i.𝔱) (z : IntegralMatrixRealization D.L c' a) : Ari_100 v.toVal (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l) a := fun k =>
    (arithmetic_bound_sq s.R pd.ok.1 pd.norm_sq_mul_pow_le_sum_of_squares.2.2.1 p z k).trans (mul_self_le_mul_self (inv_nonneg.2 (v.ν.nonneg _)) normalized_inverse_data_of_eval)
  have upper_half_plane_value_1 : SeparatingLevelCoordinates v.toVal (l.1 ^ q₁.factorization l) b.J' := separating_coordinates_map_automorphism v q0 b.rat.2.2.2.1 (.refl ℂ)
  have h_loc_8636 := t.projection_fixed_iff.2 t.2
  have unit_configuration_condition : admissible_polynomial_family_estimate l δ ∈ G D₁.L ℚ_[l] := map_mem_generated_group _ h_loc_20604.1
  have exists_simultaneous_valuation_decomposition : admissible_polynomial_family_estimate l w ∈ G D₁.L ℚ_[l] := map_mem_generated_group _ distinguished_exponent_value.1
  have u0 : s.u ≠ 0 := left_ne_zero_of_mul_eq_one s.un.2.1
  obtain ⟨P, hP⟩ := exists_polynomial_on_weight_spaces T.conjugate_matrix_action_bound.1 co (inj_on_zpow_of_order_bound u0 s.un.2.2.2) Int.cast
  obtain ⟨Q, hQ⟩ := exists_polynomial_on_weight_spaces T.conjugate_matrix_action_bound.1 (fun _ _ => mem_weight_space_iff_ad_mul_vec_eq_smul.1) Int.cast_injective.injOn (s.u ^ ·)
  have fx' {y} (p : RationalAndLocalMatrixData b v y τ.h (s.L ⊓ i.F)) {k} (g : k ∈ G D₁.L ℚ_[l]) (c : k ∈ smooth_mollifier_commutator_deriv_bound {(admissible_polynomial_family_estimate l δ).1}) : k ∈ projection_sum_smul_eq_self y :=
    mem_iff_fixed.2 (p.exists_base_coordinates_of_galois_stable_line T.mem.2.2.2.2.1 (fun x y => ⟨mul_mem (hL x) (hL y), s.fl.2.1 _ (mul_mem (hL x) (hL y)) (by
      rw [star_mul', show star (τ.h x) = -τ.h x from congrFun st x, show star (τ.h y) = -τ.h y from congrFun st y, neg_mul_neg])⟩) h_loc_20604
      (exists_approx_of_decomposition_invariant T.conjugate_matrix_action_bound.1 fun i _ y m => (hP i y m).trans (mem_weight_space_iff_ad_mul_vec_eq_smul.1 m).symm) g (mem_centralizer_singleton_iff_1.1 c))
  refine ⟨t₀, ⟨e₁, e, h, h', x, E, E', t₀, ⟨⟨by have := pd.ok.1.1; omega, ?_⟩, a0⟩, ⟨Y, j'.conjugate_matrix_action_bound hε (integral_matrix_realization_mono_2 T.conjugate_matrix_action_bound.1 (by omega))⟩,
    ⟨fun y p k => def_100 ?_, fun x y => def_100 (t.period_embedding_of_projective_criterion he (by positivity) ?_ x y), fun x y => def_100 (t.period_embedding_of_projective_criterion h_loc_8636 (by positivity) ?_ x y), ?_⟩,
    ⟨t.common_zero_iff_of_span_eq hε, h_loc_8636, he, deformed_anticommutator, (t.projection_mul_vec_eq (y := 0) (((H (.refl ℂ)).2 fun a => a.1 ⟨_, direct_sum_refl, characters_agree_refl⟩).trans intertwiner_zero.symm)).trans (mulVec_zero _)⟩,
    ⟨⟨t1, mem_centralizer_pair_iff.2 ?_⟩, fun _ => rfl, fun i y p => by rw [t2 i y p, _root_.zpow_mul, zpow_natCast]⟩,
    exists_simultaneous_valuation_decomposition, t.anticommutation_unique (by rw [← mul_assoc, (mem_weight_space_iff.1 exists_simultaneous_valuation_decomposition).2 _ (t.common_zero_iff_of_span_eq hε), mul_assoc, he]) he ((canonical_anticommutation_relations distinguished_exponent_value).mul r) r K.ww.2.1, fun k g =>
      ⟨fun o f => mem_centralizer_singleton_iff_1.2 (t.projector_mul_stabilizer hε h_loc_20604 (P := Q) (h1 ▸ exists_approx_of_decomposition_invariant T.conjugate_matrix_action_bound.1 fun i _ y m => (hQ i y m).trans (co i y m).symm) g o (mem_iff_fixed.1 f)),
        fun c => ⟨fx' j g c, fx' j' g c⟩, fun _ c => ?_⟩⟩, rfl, ⟨t.1, r, h1, x1⟩, fun σ n =>
    ⟨t.2 σ n, fun a => (H σ).1 ⟨n, _, direct_sum_refl, fun z m => a z m.1⟩ _ direct_sum_refl fun z m => a z m.1, j' σ⟩⟩
  · obtain ⟨p, p'⟩ := padic_inv_norm_le_of_dvd (l := l) (a := (2 * c₁).factorial * (scaled_mul_mem_filtration D₁.L ℤ).det) (Int.natAbs_dvd_natAbs.1 (by
      rw [Int.natAbs_mul]; exact (mul_assoc q _ _ ▸ dvd_mul_left _ q).trans exists_monic_division_degree_bound)) q0
    rw [quadratic_forms_eq_sum_embeddings q0] at p'
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_det] at p p'
    exact (inv_le_iff_one_le_mul₀ p).1 (p'.trans (pow_le_pow_right₀ l1 (by omega)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at p
    rcases p with rfl | rfl | rfl
    exacts [j.arithmetic_function_family_of_intertwining (by positivity) (derivation_pairing M.1 T.conjugate_matrix_action_bound.1) k, j'.arithmetic_function_family_of_intertwining (by positivity) (derivation_pairing M.1 T.conjugate_matrix_action_bound.1) k,
      (t.exists_alg_equiv_of_fixed_values deformed_anticommutator le_rfl).arithmetic_function_family_of_intertwining (by positivity) (x1 ▸ derivation_pairing M.2.1 T.conjugate_matrix_action_bound.2.1) k]
  · rw [r]; exact SeparatingLevelCoordinates.mul (fun x y => (pd.norm_sq_mul_pow_le_sum_of_squares.1 x y).trans normalized_inverse_data_of_eval) upper_half_plane_value_1 (by positivity) (by positivity)
  · rw [t.1]; exact fun x y => (upper_half_plane_value_1 x y).trans (le_mul_of_one_le_left (by positivity) evr_100)
  · rw [inv_mul_cancel]
    exact ⟨fun x y => (separating_identity x y).trans (one_le_pow₀ l1), fun x y => (separating_identity x y).trans (one_le_pow₀ l1)⟩
  · rintro _ (rfl | rfl) <;> apply matrix_submodule_bound_combined
    · rw [(mem_weight_space_iff.1 unit_configuration_condition).1, t.exists_base_coordinates_of_galois_stable_line hε unit_configuration_condition (canonical_anticommutation_relations h_loc_20604) deformed_anticommutator (by rw [x1, co 0 _ T.conjugate_matrix_action_bound.2.2.1, zpow_zero, one_smul])]
    · rw [(mem_weight_space_iff.1 exists_simultaneous_valuation_decomposition).1, t.exists_base_coordinates_of_galois_stable_line hε exists_simultaneous_valuation_decomposition (canonical_anticommutation_relations distinguished_exponent_value) deformed_anticommutator (by rw [x1, mem_iff_fixed.1 (K.ww.2.2.1 _ M.2.1)])]
  · obtain ⟨k₀, g₀, a1, a2⟩ := (hE _ _ _ _ _ b hε).2.2 (.refl ℂ) _ (map_mem_generated_group v.κ g)
    replace a1 : CanonicalAnticommutationRelations b v k.1 k₀.1 := a1
    have := (K.ww.2.2.2.2.2.2.2 k₀ g₀).2 _ T.mem.2.2.2.2.1 T.mem.1 ⟨mem_centralizer_singleton_iff_1.2 (commute_of_idempotent_blocks ((mem_weight_space_iff.1 g₀).2 _ hε)
      ((mem_weight_space_iff.1 K.ww.1).2 _ hε) a2 (.inr (((canonical_anticommutation_relations distinguished_exponent_value).mul a1).exists_universal_support_polynomial (mem_centralizer_singleton_iff_1.1 c.1 ▸ a1.mul (canonical_anticommutation_relations distinguished_exponent_value))))),
      mem_iff_fixed.2 (by rw [← h1, ← a1.exi_110, mem_iff_fixed.1 c.2])⟩
    exact mem_centralizer_singleton_iff_1.2 (t.anticommutation_unique (by rw [← mul_assoc, he]) (by rw [← mul_assoc, (mem_weight_space_iff.1 g).2 _ (t.common_zero_iff_of_span_eq hε), mul_assoc, he]) (r.mul a1)
      (a1.mul r) (mem_centralizer_singleton_iff_1.1 this))
end finite_scale_index.finitary_prime_condition.Adj_101
