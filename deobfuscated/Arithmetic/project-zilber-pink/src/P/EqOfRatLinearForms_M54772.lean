import P.ValuationComparisonOfLinearForms_M77990
import P.PowerBasisDifferentBound_M82393

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.prime_bound_condition_1
open Matrix Finset finite_scale_index.has_prescribed_valuation_exponents finite_scale_index.L finite_scale_index.BinaryPolynomial_1.A Complex
open fib_100 (CanonicalAnticommutationRelations block_diagonal_adjoint thi_100)
section
variable {n m : ℕ} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {L : IntegralLieBracket n} {L' : IntegralLieBracket m}
theorem eq_of_rat_linear_forms {a b : complex_coordinate_condition n R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b :=
  sub_eq_zero.1 (exists_ring_hom_extension_of_integral_2 fun φ => _root_.funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem linear_map_comp_zero (φ : R →ₗ[ℚ] ℚ) : φ ∘ (0 : complex_coordinate_condition n R) = 0 := _root_.funext fun _ => map_zero φ
theorem polynomial_coordinate_bound (τ : R →+* R') {α : Matrix (Fin m) (Fin n) ℚ} {t t'} (h : ad L' R t' * map_mod_principal R α = map_mod_principal R α * ad L R t) :
    ad L' R' (τ ∘ t') * map_mod_principal R' α = map_mod_principal R' α * ad L R' (τ ∘ t) := by
  rw [← valuation_bound_of_canonical_data, ← valuation_bound_of_canonical_data, ← show (map_mod_principal R α).map τ = map_mod_principal R' α from Matrix.ext fun _ _ => map_ratCast τ _, ← Matrix.map_mul, h, Matrix.map_mul]
end
def multivariate_polynomial_valuation_condition : Prop := ∀ (D D' : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily) σ U α y y' (l : ℕ) [Fact l.Prime] (g : transform_compatible D.n ℚ_[l]) (g' : transform_compatible D'.n ℚ_[l]),
  CanonicalAnticommutationRelations D D' U α y y' → preserves_invariant_tensors C y σ g → preserves_invariant_tensors C' y' σ g' → ∀ a ∈ map_aeval_eq_zero_of_ker_le l U, g *ᵥ a ∈ map_aeval_eq_zero_of_ker_le l U ∧ g' *ᵥ map_mod_principal _ α *ᵥ a = map_mod_principal _ α *ᵥ g *ᵥ a
theorem level_correspondence_compatibility_1 (map_ring_bifiltration_exp_mul_exp : fib_100.binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (m0 : fib_100.integer_exponent_data) (k : fib_100.K) (matrix_reduction_of_auxiliary_bounds : fib_100.differential_continuity_condition_35) (canonical_height_estimate : fib_100.even_theta_number_field_differential_condition) (pc : fib_100.joint_weight_filtration) : multivariate_polynomial_valuation_condition := by
  rintro D D' C C' σ U α y y' l _ g g' partial_derivative_relations ⟨u, m, t⟩ ⟨u', m', t'⟩ a h
  obtain ⟨E, e, P, valuation_bound_polynomial_eval, matrix_family_bilinear_form, co⟩ := pc D D' C C'
  obtain ⟨G, transfer_invariant_valuation_predicate⟩ := (canonical_height_estimate D D' E e valuation_bound_polynomial_eval).1 U α
  have c := fib_100.descends_to_subfield.prefix_permutation_of_compatibility map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds co ((matrix_family_bilinear_form σ _ _ fun N => block_diagonal_adjoint e (u N) (u' N)).2 ⟨_, _, _, _, _, _, m, m', rfl, rfl,
    fun _ _ _ _ => by simp⟩) ((((canonical_height_estimate D D' E e valuation_bound_polynomial_eval).2.2 _ _ G transfer_invariant_valuation_predicate).2.2 _ _).2 partial_derivative_relations)
  have T : converges_adically (fun N => block_diagonal_adjoint e (u N) (u' N)) (block_diagonal_adjoint e g g') := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · simpa [block_diagonal_adjoint] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j
    · simp [block_diagonal_adjoint]
    · simp [block_diagonal_adjoint]
    · simpa [block_diagonal_adjoint] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t' i) j
  have pp : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) a a', φ ∘ thi_100 e a a' = thi_100 e (φ ∘ a) (φ ∘ a') := fun φ a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [thi_100]
  have bp : ∀ a a', block_diagonal_adjoint e g g' *ᵥ thi_100 e a a' = thi_100 e (g *ᵥ a) (g' *ᵥ a') := fun a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [block_diagonal_adjoint, thi_100, mulVec, dotProduct, ← e.sum_comp]
  have q : ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ (g *ᵥ a) ∈ U ∧ φ ∘ (g' *ᵥ map_mod_principal _ α *ᵥ a) = α *ᵥ (φ ∘ (g *ᵥ a)) := fun φ => by
    obtain ⟨x, hx, z⟩ := (transfer_invariant_valuation_predicate _).1 (mem_rat_span_iff_forall_linear.1 (T.operator_relations_of_anticommutation c (thi_100 e a (map_mod_principal _ α *ᵥ a)) (mem_rat_span_iff_forall_linear.2 fun φ =>
      (transfer_invariant_valuation_predicate _).2 ⟨_, mem_rat_span_iff_forall_linear.1 h φ, by rw [pp, map_sum_mul_of_mem_subfield]⟩)) φ)
    rw [bp, pp] at z
    obtain ⟨rfl, z⟩ := Sum.elim_eq_iff.1 (e.symm.surjective.injective_comp_right z)
    exact ⟨hx, z⟩
  exact ⟨mem_rat_span_iff_forall_linear.2 fun φ => (q φ).1, eq_of_rat_linear_forms fun φ => (q φ).2.trans (map_sum_mul_of_mem_subfield φ α _).symm⟩
def even_theta_relations_condition_3 (S : DerivationEmbeddingInvariance) : Prop := embedding_family_condition S fun D x k _ _ P => D.complex_matrix_function_condition x → matrix_point_compatibility x (lie_residual_commutes (S.C D) k x P)
theorem transfer_of_closed_preimages (eta_100 : polynomial_relation_condition_18) (t1 : polynomial_family_property_1) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (fin : complex_family_condition) (g_of_lefschetz_and_symmetric_operators : has_prescribed_valuation_exponents.analytic_number_field_condition_1) (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) (en : Top.absolute_value_extension_condition) (ln : multivariate_polynomial_valuation_condition) {S : DerivationEmbeddingInvariance}
    (rc : even_theta_relations_condition S) : even_theta_relations_condition_3 S := by
  intro D x k l _ P h c
  classical
  obtain ⟨D', α, z, U₀, affine_lie_morphism_of_torsion_fixed, ⟨-, E, p, pa, -⟩, -⟩ := en D
  obtain ⟨⟨U, is_integrally_closed_mv_polynomial_fin, eventually_one_le_weighted_norm_sq, hU⟩, s1⟩ := weighted_monomial_mem D
  have X := c.1
  have X' := affine_lie_morphism_of_torsion_fixed.mem x X
  have e0 : ad D'.L ℝ (exists_positive_trace_ratio α *ᵥ x + z) * map_mod_principal ℝ α = map_mod_principal ℝ α * ad D.L ℝ x := by
    rw [ad_add_3, Matrix.add_mul, show ad D'.L ℝ z * map_mod_principal ℝ α = 0 from affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator.1, add_zero, lie_map_intertwines_adjoint affine_lie_morphism_of_torsion_fixed.lie]; rfl
  have lie : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by
    rw [mulVec_mulVec, affine_lie_morphism_of_torsion_fixed.lie, ← mulVec_mulVec]
  obtain ⟨𝔱, mt, -⟩ := exists_root_extension X (small_range_sequence_of_det X).2.2 (compatible_lattice_action_lift c.2)
  obtain ⟨h_arg_1795, mt', -⟩ := exists_root_extension X' (U := D'.subobject_of_weighted_submodule z ⊔ (D.subobject_of_weighted_submodule x).map α.mulVecLin) (by
    rw [derivation_residue_sup, map_mem_of_generators_mem, add_comm]
    exact Submodule.add_mem_sup (mem_residue_set_sinf.2 fun _ h => h.2) ⟨x, (small_range_sequence_of_det X).2.2, rfl⟩) (sup_le_denominator_closure (compatible_lattice_action_lift affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator.2) (by
      rintro _ ⟨a, p, rfl⟩
      refine mem_matrix_centralizer_iff.2 ?_
      rintro _ ⟨b, q, rfl⟩
      exact (lie b a).symm.trans (by rw [mem_matrix_centralizer_iff.1 (compatible_lattice_action_lift c.2 p) b q, mulVec_zero])) (sInf_le ⟨common_denominator_subobject, mem_real_span_of_rational_duals.2 fun φ => mem_matrix_centralizer_iff.2 (by
        rintro _ ⟨a, -, rfl⟩
        rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, mulVecLin_apply, ← lifted_matrix_mul_vec, mulVec_mulVec, affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator.1, zero_mulVec, linear_map_comp_zero, neg_zero])⟩))
  generalize exists_positive_trace_ratio α *ᵥ x + z = x' at X' e0 mt'
  have e1 : ∀ a, ad D'.L ℝ x' *ᵥ cartier_operator_of_perfect_field (α *ᵥ a) = exists_positive_trace_ratio α *ᵥ ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field a := fun a => by
    rw [← lifted_matrix_mul_vec, mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ _) e0
  obtain ⟨k', h', -⟩ := (g_of_lefschetz_and_symmetric_operators D' (S.C D')).2 _ (exists_field_containing_roots mt')
  obtain ⟨H1, H2⟩ := matrix_compatibility_of_analytic (exists_field_containing_roots mt') (rc D' _ k' l P h' ⟨E, p, pa⟩ (exists_field_containing_roots mt'))
  have cm : D.exists_common_valuation_denominator U ≤ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule x) := fun a p => ((s1 x X).1 a).2 ((eventually_one_le_weighted_norm_sq a).1 p x X)
  have bounded_polynomial_projection : ∀ a, ∃ u ∈ U, ∃ c ∈ D.exists_common_valuation_denominator U, u + c = a := fun a => Submodule.mem_sup.1 (is_integrally_closed_mv_polynomial_fin.sup_eq_top.ge trivial)
  have tendsto_inv_pow_at_top_zero : ∀ σ : InvariantTensorStabilizer, ad D'.L ℂ (σ ∘ (I • block_mem_lie_algebra_iff x')) * map_mod_principal ℂ α = map_mod_principal ℂ α * ad D.L ℂ (σ ∘ (I • block_mem_lie_algebra_iff x)) := fun σ => polynomial_coordinate_bound (σ : ℂ →+* ℂ) (by
    rw [ad_smul_of_comm_ring, ad_smul_of_comm_ring, Matrix.smul_mul, Matrix.mul_smul]; exact congrArg _ (polynomial_coordinate_bound ofRealHom e0))
  have up : ∀ t' ∈ exists_uniform_bound_of_small_sq_integral (D'.subobject_of_weighted_submodule x'), ∃ t ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x), ad D'.L ℂ t' * map_mod_principal ℂ α = map_mod_principal ℂ α * ad D.L ℂ t := fun t' q => by
    rw [associated_subspace_eq_span_orbit mt'] at q
    induction q using Submodule.span_induction with
    | mem _ h => obtain ⟨σ, rfl⟩ := h; exact ⟨_, associated_subspace_eq_span_orbit mt ▸ Submodule.subset_span ⟨σ, rfl⟩, tendsto_inv_pow_at_top_zero σ⟩
    | zero => exact ⟨0, zero_mem _, by simp [ad_zero_2]⟩
    | add _ _ _ _ p q =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, evr_100, blm_100⟩ := q
      exact ⟨a + b, add_mem a1 evr_100, by rw [ad_add_3, ad_add_3, Matrix.add_mul, Matrix.mul_add, a2, blm_100]⟩
    | smul r _ _ p =>
      obtain ⟨a, a1, a2⟩ := p
      exact ⟨r • a, Submodule.smul_mem _ r a1, by rw [ad_smul_of_comm_ring, ad_smul_of_comm_ring, Matrix.smul_mul, Matrix.mul_smul, a2]⟩
  have exists_bounded_integer_kernel_generators : ∀ w, map_mod_principal ℂ α *ᵥ w = 0 → w ∈ exists_uniform_bound_of_small_sq_integral (D.exists_common_valuation_denominator U) := fun w q => mem_cell_iff_scaled_bounds.2 fun φ => (eventually_one_le_weighted_norm_sq _).2 (affine_lie_morphism_of_torsion_fixed.ker _ (by rw [← map_sum_mul_of_mem_subfield, q, linear_map_comp_zero]))
  have r1 : ∀ {σ g Y g' Y'}, PlaneCurveParametrizationData (S.C D) x σ g Y → PlaneCurveParametrizationData (S.C D') x' σ g' Y' → ad D'.L ℂ (P.j ∘ Y') * map_mod_principal ℂ α = map_mod_principal ℂ α * ad D.L ℂ (P.j ∘ Y) ∧
      P.j ∘ Y ∈ exists_uniform_bound_of_small_sq_integral (D.exists_common_valuation_denominator (D.exists_common_valuation_denominator U)) := fun {σ g Y g' Y'} r r' => by
    have shifted_commutator_sandwich_eq_zero : ∀ a ∈ D.exists_common_valuation_denominator U, ad D.L _ Y *ᵥ eigenvalue_valuation_eq_of_integral_left_mul _ a = 0 := fun a p => (coefficient_bound_of_algebraic_independence eta_100 P r.2).map_coefficients_of_algebra_compatibility (r.1.exists_base_coordinates_of_galois_stable_line t1 a (cm p))
    refine ⟨polynomial_coordinate_bound P.j (evaluation_extension_eq fun a => ?_), comp_chart_mem_uniform_family _ (mem_rat_span_iff_forall_linear.2 fun φ => mem_matrix_centralizer_iff.2 fun a p => by
      rw [ad_mul_vec_eq_neg_swap, ← map_ad_mul_vec_3, shifted_commutator_sandwich_eq_zero a p, linear_map_comp_zero, neg_zero])⟩
    obtain ⟨u, p, c, q, rfl⟩ := bounded_polynomial_projection a
    rw [← mulVec_mulVec, ← mulVec_mulVec, valuation_eigenvalue_add, mulVec_add, mulVec_add, mulVec_add, shifted_commutator_sandwich_eq_zero c q, add_zero, reduction_mul_vec α c,
      (coefficient_bound_of_algebraic_independence eta_100 P r'.2).map_coefficients_of_algebra_compatibility (r'.1.exists_base_coordinates_of_galois_stable_line t1 _ ((((weighted_monomial_mem D').2 x' X').1 _).2 ((e1 c).trans (by rw [(eventually_one_le_weighted_norm_sq c).1 q x X, mulVec_zero])))), add_zero]
    exact ((coefficient_bound_of_algebraic_independence eta_100 P r.2).int (coefficient_bound_of_algebraic_independence eta_100 P r'.2) (ln D D' _ _ σ U α x x' l g g' ⟨(hU x X).1, X', fun a _ => ⟨fun b _ => lie a b, e1 a⟩⟩ r.1 r'.1)
      (Submodule.subset_span ⟨u, p, rfl⟩)).2
  have extend_with_witnesses : lie_residual_commutes (S.C D) k x P ≤ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) := both eta_100 P integral_base_of_positive_level fin h h' fun σ g Y g' Y' r r' q => by
    obtain ⟨t, a, b⟩ := up _ (H1 q)
    obtain ⟨b', d⟩ := r1 r r'
    refine sub_eq_zero.1 (exists_ring_hom_extension_of_integral_2 (v := P.j ∘ Y - t) fun φ => eq_zero_of_ad_eq_zero (L := D.L) D.mem (Matrix.ext_iff_mulVec.2 fun w => ?_)) ▸ a
    obtain ⟨u, p, c, q, rfl⟩ := bounded_polynomial_projection w
    have n := mem_cell_iff_scaled_bounds.1 (exists_bounded_integer_kernel_generators (ad D.L ℂ (P.j ∘ Y - t) *ᵥ eigenvalue_valuation_eq_of_integral_left_mul ℂ u) (by
      rw [mulVec_mulVec, ad_sub_1, Matrix.mul_sub, ← b, b', sub_self, zero_mulVec])) φ
    rw [map_ad_mul_vec_3] at n
    rw [mulVec_add, ad_mul_vec_eq_neg_swap _ c, mem_matrix_centralizer_iff.1 (mem_cell_iff_scaled_bounds.1 (sub_mem d (mem_complexification_mono (denominator_matrices_commute cm) a)) φ) c q, neg_zero, add_zero, zero_mulVec]
    refine Submodule.disjoint_def.1 is_integrally_closed_mv_polynomial_fin.disjoint _ ?_ n
    obtain ⟨u', p', c', q', e⟩ := bounded_polynomial_projection (φ ∘ (P.j ∘ Y - t))
    rw [← e, ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap c', mem_matrix_centralizer_iff.1 q' u p, neg_zero, add_zero]
    exact (hU x X).1.1.2.1 _ p' _ p
  refine ⟨extend_with_witnesses, fun ι _ m w ω a b => ?_⟩
  choose ω' hω using fun i => valuation_div_lt_one_iff (L := D'.L) (map_mod_principal ℂ α *ᵥ w i)
  have v1 : ∀ i, m i ≠ 0 → ∀ t ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x), ∀ t', ad D'.L ℂ t' * map_mod_principal ℂ α = map_mod_principal ℂ α * ad D.L ℂ t →
      ad D'.L ℂ t' *ᵥ map_mod_principal ℂ α *ᵥ w i = ω i t • map_mod_principal ℂ α *ᵥ w i := fun i n t p t' e => by
    rw [mulVec_mulVec, e, ← mulVec_mulVec, (a i n).2 t p, mulVec_smul]
  have key : ∀ t ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x), ∀ t', ad D'.L ℂ t' * map_mod_principal ℂ α = map_mod_principal ℂ α * ad D.L ℂ t →
      (∑ i, ((if map_mod_principal ℂ α *ᵥ w i = 0 then 0 else m i : ℚ) : ℂ) • ω' i) t' = (∑ i, (m i : ℂ) • ω i) t := fun t p t' e => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases n : m i = 0
    · simp [n]
    split_ifs with s
    · simp [(smul_eq_zero.1 (((a i n).2 t p).symm.trans (adjoint_vanishes_on_orthogonal cm p (exists_bounded_integer_kernel_generators _ s)))).resolve_right (a i n).1]
    · simp [hω i s t' _ (v1 i n t p t' e)]
  have := H2 ι _ _ ω' (fun i n => by
    have n := ite_ne_left_iff.1 n
    refine ⟨n.1, fun t' q => ?_⟩
    obtain ⟨t, p, e⟩ := up t' q
    rw [hω i n.1 t' _ (v1 i n.2.symm t p t' e), v1 i n.2.symm t p t' e])
    (both eta_100 P integral_base_of_positive_level fin h' h fun σ g' Y' g Y r' r q => (key _ (extend_with_witnesses q) _ (r1 r r').1).trans (b q))
  refine (associated_subspace_eq_span_orbit mt).trans_le (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => ?_))
  exact (key _ (associated_subspace_eq_span_orbit mt ▸ Submodule.subset_span ⟨σ, rfl⟩) _ (tendsto_inv_pow_at_top_zero σ)).symm.trans (this (associated_subspace_eq_span_orbit mt' ▸ Submodule.subset_span ⟨σ, rfl⟩))

end finite_scale_index.BinaryPolynomial_1.prime_bound_condition_1
