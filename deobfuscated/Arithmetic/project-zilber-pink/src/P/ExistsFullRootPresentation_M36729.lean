import P.ExistsAlgEquivOfFixedValues_M32383
import P.Matrix_Finset_M81170
import P.AlgebraicIndependentOfAdjoinEqTop_M45373
import P.SubmoduleLimitModel_M97263
import P.TangentMinorCrossIdentity_M02029
import P.ExistsIndependentDescent_M29557

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Complex Finset Lie
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over valuative_differential_condition)
open polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120 RationalLieEmbedding ContainsSpecialLinear_1 valuation_differential_condition_1)
open LT.A (InvariantTensorStabilizer theta_ratio_product_eq mu_conjugate_eq_neg)
variable {n r : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} {E : BoundedLieFiltration} {A : Matrix (Fin r) (Fin r) ℤ}

theorem integer_weight_of_tensor_stabilizer (P : ComplexVectorPairData L J E A ⊤) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (cm : complex_matrix_function_condition E) (σ : InvariantTensorStabilizer) : integer_weight_condition A (P.μ σ) := by
  rintro _ ⟨i, m, o, rfl⟩
  have partial_derivative_relations := (LT.M.ModularBranchData.partial_derivative_relations P cm σ).2
  have k : ∀ (w : LT.M.G L) (c : ℂ), ad L ℂ (block_mem_lie_algebra_iff J) *ᵥ w = (I * c) • w ↔ ⁅show LT.M.G L from (2 : ℂ) • block_mem_lie_algebra_iff J, w⁆ = (c * (2 * I)) • w :=
    fun w c => (smul_right_injective (complex_coordinate_condition n ℂ) (two_ne_zero' ℂ)).eq_iff.symm.trans (Eq.congr
      ((smul_mulVec _ _ _).symm.trans (congrArg (· *ᵥ w) (finite_scale_index.L.ad_smul_of_comm_ring _ _).symm)) ((smul_smul _ _ _).trans (congrArg (· • w) (by ring))))
  obtain ⟨w, z, -, e⟩ : LT.M.integer_family_weight_condition (LT.M.G L) (show LT.M.G L from (2 : ℂ) • block_mem_lie_algebra_iff J) (P.μ σ i * (2 * I)) A (fun i => σ ∘ P.e i)
      (fun i => σ ∘ P.f i) (P.μ σ) (A i) m := by
    induction o with
    | z => exact ⟨_, Top.U.ModularBranchData.eval_ne_zero_iff_eventually P σ i, fun j => (partial_derivative_relations.he i j).trans (by rw [zero_vecMul, sub_zero]; exact (Int.cast_smul_eq_zsmul ℂ (A i j) (σ ∘ P.e i)).symm),
        ((k _ _).1 (P.con_105 σ i)).trans (by simp)⟩
    | s m j _ ih => exact ih.s partial_derivative_relations P.operator_relations_of_anticommutation.1.two (Top.U.ModularBranchData.eval_ne_zero_iff_eventually P σ) (fun i => ⟨(k _ _).1 (P.con_105 σ i),
        neg_mul (P.μ σ i : ℂ) _ ▸ (k _ _).1 (mul_neg I (P.μ σ i : ℂ) ▸ LT.M.ModularBranchData.weighted_product_bound P cm σ i)⟩) j
  rw [← sub_mul, ← k, ← Int.cast_sub] at e
  rw [sub_dotProduct, single_dotProduct, one_mul]
  generalize P.μ σ i - m ⬝ᵥ P.μ σ = t at e
  change complex_coordinate_condition n ℂ at w
  replace e : ad L ℂ (block_mem_lie_algebra_iff J) *ᵥ w = (I * t) • w := e
  have b := congrArg (· *ᵥ w) (finite_scale_index.L.ad_cube_eq_neg blo_104)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at b
  have d : ((t * ((t - 1) * (t + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ z b - ((t : ℂ) ^ 3 * (I * I - 1) + t) * I_mul_I
  simp only [Int.cast_eq_zero, mul_eq_zero] at d
  exact abs_le.2 (by omega)
theorem mat_110 (cm : complex_matrix_function_condition E) : ∃ p : InvariantTensorStabilizer → Prop, ∀ σ τ : InvariantTensorStabilizer, ((∀ x ∈ E, τ x = σ x) → (p τ ↔ p σ)) ∧
    ((∀ x ∈ E, τ x = star (σ x)) → (p τ ↔ ¬ p σ)) := by
  obtain ⟨a, m, z⟩ := cm.2.1
  refine ⟨fun σ => 0 < (σ a).im, fun σ τ => ⟨fun h => by simp only [h a m], fun h => ?_⟩⟩
  have : (σ a).im ≠ 0 := fun e => z (conj_eq_iff_im.1 (σ.injective ((cm.2.2 σ a m).2.trans (conj_eq_iff_im.2 e))))
  simp [h a m, this.le_iff_lt]
def reindex_sum_matrix (P : ComplexVectorPairData L J E A ⊤) (e : Fin r ≃ Fin r) : ComplexVectorPairData L J E (A.submatrix e e) ⊤ :=
  ⟨P.e ∘ e, P.f ∘ e, P.c ∘ e, fun σ => P.μ σ ∘ e, ⟨⟨fun i => P.operator_relations_of_anticommutation.1.two _, fun i j h => P.operator_relations_of_anticommutation.1.neg _ _ (e.injective.ne h),
    let ⟨d, a, b⟩ := P.operator_relations_of_anticommutation.1.pos; ⟨d ∘ e, fun i => a _, (congrArg PosDef (Matrix.ext fun i j => by simp)).mp (b.submatrix e.injective)⟩,
    fun S a b => Set.eq_univ_of_forall fun i => e.injective.mem_set_image.1 ((P.operator_relations_of_anticommutation.1.con (e '' S) (a.image e)
      (Set.forall_mem_image.2 fun i m => e.surjective.forall.2 fun j z => ⟨j, b i m j z, rfl⟩)).ge trivial)⟩, P.operator_relations_of_anticommutation.2⟩,
    fun i => P.mem _, fun i j => (P.rel _ _).imp_right fun h k => h (e.injective.ne k), fun σ i => P.con_105 σ _,
    fun σ i j => P.tor σ _ _, ⟨⟨P.gen.1.1, fun σ i => P.gen.1.2 σ _⟩, fun _ h => P.gen.2 ⟨h.1, fun σ =>
      e.surjective.forall.2 (h.2 σ)⟩⟩, fun W a b σ i j => P.eval_eq_zero_of_mapped_theta_vanishing W a (e.surjective.forall.2 b) σ _ _⟩
theorem exists_full_root_presentation (mv : valuation_subring_extension_condition) (tb : minimal_polynomial_field_condition) {D : IsHypersurfacePresentation} (a : valuative_differential_condition D) (b : valuation_differential_condition_1 D) : ∃ J ∈ D.X, ∃ (E : BoundedLieFiltration) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) ℤ) (P : ComplexVectorPairData D.L J E A ⊤), complex_matrix_function_condition E ∧ P.Full_1 ∧ RootEnumerationCertificate A (Set.range P.μ) := by
  classical
  obtain ⟨J, x, E, r, A, P, cm, F, auxiliary_polynomial_substitution_1, r2⟩ := b
  have x' := connectedComponentIn_subset _ _ x
  have commute_ad : D.X = prime_quotient_substitution_relations D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := mat_110 cm
  have polynomial_family_relation_of_det_bound : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.exists_alg_equiv_of_fixed_values, ((hp σ _).2 fun _ _ => rfl).2 h, mu_conjugate_eq_neg P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.exists_nonzero_weight_of_nonzero_ideal P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.lie_norm_bound _ _ J x').2.2.2.2.2.1 _ (commute_ad.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.operator_relations_of_anticommutation.1 auxiliary_polynomial_substitution_1 r2 (Set.forall_mem_image.2 fun σ _ => integer_weight_of_tensor_stabilizer P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, polynomial_family_relation_of_det_bound σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m⟩ := mv _ _ J x' E r _ (reindex_sum_matrix P e) cm (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (complex_parameter_condition_1 _ · _) (neg_neg _)).mp (Top.U.lie_constraints_neg (h _ (polynomial_family_relation_of_det_bound σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, mu_conjugate_eq_neg P k]
  refine ⟨J', commute_ad.ge y, E, r, _, P', cm, F', m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, polynomial_family_relation_of_det_bound σ k, (neg_neg _).symm⟩]
theorem trace_square_eq_scalar_form {D : IsHypersurfacePresentation} {m : ℕ} {ϱ : Fin D.n → transform_compatible m ℚ} {q : ℚ} (h : ∀ x, (eval_comp_const ϱ x * eval_comp_const ϱ x).trace = q * (x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ x))
    (v : complex_coordinate_condition D.n ℝ) : ((∑ k, v k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) ^ 2).trace = q * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) := ofReal_injective (by
  rw [ofReal_mul, LT.A.block_pairing_formula, ofReal_ratCast, ← h]
  simp [sq, trace, mul_apply, eval_comp_const, com_124, bifiltration_and_deriv_compatibility_of_over, block_mem_lie_algebra_iff, Matrix.sum_apply])

theorem minimal_polynomial_condition_5 : minpoly_intermediate_field_condition := by
  intro mv tb lv eventually_exists_algebraic_model psi quasiperiodic_lift_of_embedding_data cut sub prime_polynomial_of_degree_bound scale_constraint_of_fiber_hypotheses gen exists_universal_support_polynomial D h_loc_14320 hecke_transform map_polynomial_coefficients_2
  classical
  obtain ⟨J, blo_104, E, r, A, P, cm, F, ϖ, s, col, I', β₀, π, t⟩ := exists_full_root_presentation mv tb h_loc_14320 map_polynomial_coefficients_2
  obtain ⟨p, hp⟩ := mat_110 cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ : ∃ n : InvariantTensorStabilizer → ℤ, (∀ σ τ : InvariantTensorStabilizer, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ bounded_lattice_pairs_of_mem s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, theta_ratio_product_eq P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, mu_conjugate_eq_neg P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.exists_alg_equiv_of_fixed_values, mu_conjugate_eq_neg P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  obtain ⟨η, hη, ρ, m, β, ϱ, ψ, a, z, M⟩ := quasiperiodic_lift_of_embedding_data D J E r A P ϖ s col n blo_104 cm F t.ws n1
  have norm_sq_mul_pow_le_sum_of_squares := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, exists_square_decomposition_of_quartic⟩ := lv r A ϖ s col E η P.μ t.ws hη norm_sq_mul_pow_le_sum_of_squares
  replace eventually_exists_algebraic_model := eventually_exists_algebraic_model r A ϖ s col E η P.μ t.ws hη norm_sq_mul_pow_le_sum_of_squares
  replace psi := psi r A ϖ s col E η P.μ t.ws hη norm_sq_mul_pow_le_sum_of_squares
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : InvolutionPreservingRepresentation s), PadicComplexRealization J E h ν (local_number_field_estimate A ϖ s col univ) ρ β ϱ ψ a z n →
      WeightedUnitaryPair E h ν (local_number_field_estimate A ϖ s col univ) K K' → ∀ i, PadicComplexRealization J E h ν (local_number_field_estimate A ϖ s col univ) (![ρ, exists_alg_equiv_of_fixed_values ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (prime_polynomial_of_degree_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', shifted_commutator_sandwich_eq_zero, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := eventually_exists_algebraic_model univ I' β₀ π t.matrix_reduction_of_auxiliary_bounds
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.sum_mul_vec_smul.1).2 _ _ K K' (fun i => (exists_square_decomposition_of_quartic _ _ _ t.matrix_reduction_of_auxiliary_bounds i (π i)).1) (shifted_commutator_sandwich_eq_zero _ subset_rfl) ad_mul_vec_eq_inclusion_mul_ad_mul_projection h_loc_14320 hecke_transform map_polynomial_coefficients_2
  have entrywise_finite_place_sum := two ρ β K K' M (shifted_commutator_sandwich_eq_zero _ subset_rfl)
  have ad : ∀ i, period_map_absolute_value_bound (![ρ, exists_alg_equiv_of_fixed_values ρ K K'] i) (valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (prime_polynomial_of_degree_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (entrywise_finite_place_sum i)).2.1 (weighted_derivative_sequence (bounded_lattice_pairs_of_mem s (I' i) (π i))) fun p q => by
    rw [weighted_derivative_sequence, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  obtain ⟨o, N₀, is_compatible_lie_extension, ho⟩ := t.pr
  have p1 := fun i => scale_constraint_of_fiber_hypotheses _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (entrywise_finite_place_sum i) _ _ _ _ N₀ _ (exists_square_decomposition_of_quartic _ _ _ t.matrix_reduction_of_auxiliary_bounds i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (power_growth_estimate_of_le_pow i) ((ho i).2 ▸ (exists_square_decomposition_of_quartic _ _ _ t.matrix_reduction_of_auxiliary_bounds i (π i)).2 o (ho i).1)
  obtain ⟨-, -, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := prime_polynomial_of_degree_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (shifted_commutator_sandwich_eq_zero _ subset_rfl) (scaled_product_le_scaled_sq col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.scaled_mul_mem_filtration
  have exists_symplectic_action_with_shift : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.definable_exists_bounded_degree o).imp fun _ => mem_filter.2)
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 exists_symplectic_action_with_shift
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, aeval_eq_zero_iff_of_prime_relation (τ i) y = y → ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (τ i) v = v →
      ((∑ k, v k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 mem_subfield_of_algebraic_sequence v triple_sub_one_mul_eq_zero u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 mem_subfield_of_algebraic_sequence).2 v triple_sub_one_mul_eq_zero u4), trace_square_eq_scalar_form hq]
    push_cast
    ring⟩
  refine ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨c, ⟨⟨bracket_quadratic_form_le, definable_formula_exists_arrays, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, blo_104, fun i => (c.inv i).2.2.2, c.tr⟩, eva_104⟩, definable_exists_finite_coefficient_data,
    fun i => (p1 i).2.1, g2, fun i => ?_⟩, normal_level_polynomial_bound, _, pr⟩
  have lv := (exists_square_decomposition_of_quartic _ _ _ t.matrix_reduction_of_auxiliary_bounds i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, R⟩ := sub _ _ _ _ _ _ _ _ (entrywise_finite_place_sum i).sum_mul_vec_smul.1 _ _ _ lv (ad i) (c.inv i).1 (c.inv i).2.2.2 hecke_transform
  obtain ⟨k, g, β', t1, t2⟩ := t.split_frame_polynomial_bound i
  obtain ⟨G, G', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := eventually_exists_algebraic_model _ _ β' 0 t1
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', exi_122, evr_100⟩ := mem_subfield_of_algebraic_sequence _ _ G G' (fun j => (exists_square_decomposition_of_quartic _ _ _ t1 j 0).1) (shifted_commutator_sandwich_eq_zero _ subset_rfl) ad_mul_vec_eq_inclusion_mul_ad_mul_projection s1.hom.1 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos
  obtain ⟨U', un⟩ := psi _ _ _ g t2 (t1.sub 0).2
  have M' := two _ _ G G' (entrywise_finite_place_sum i) (shifted_commutator_sandwich_eq_zero _ (subset_univ _))
  have lie_bracket_eq_zero_of_ne := he i
  generalize ![ρ, exists_alg_equiv_of_fixed_values ρ K K'] i = ρ at M' R u1 exi_122 evr_100
  generalize ![β, K' * β] i = β at M' lie_bracket_eq_zero_of_ne
  have all : ∀ j, HermitianLieRepresentation H J' E h ν (local_number_field_estimate A ϖ s col (I' i)) (![ρ, exists_alg_equiv_of_fixed_values ρ G G'] j ∘ₗ (com_124 φ).mulVecLin) ∧ period_map_absolute_value_bound (![ρ, exists_alg_equiv_of_fixed_values ρ G G'] j ∘ₗ
      (com_124 φ).mulVecLin) (valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (univ.image g) 0)) (τ' j) ∧ derivation_order_submodule (![β, G' * β] j) (weighted_derivative_sequence (bounded_lattice_pairs_of_mem s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, exi_122, lie_bracket_eq_zero_of_ne⟩, u1 G G' (shifted_commutator_sandwich_eq_zero _ subset_rfl), evr_100, ?_⟩
    have ist_101 := (shifted_commutator_sandwich_eq_zero _ subset_rfl).inv.1
    show G' * β * com_124 (e i) = weighted_derivative_sequence (bounded_lattice_pairs_of_mem s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * com_124 (e i) = _ from lie_bracket_eq_zero_of_ne, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← ist_101, ← mul_assoc, mul_assoc G', mul_106 _ lv.cont_diff_at_smul_fderiv_apply.2.2, ← mul_assoc,
      mul_eq_one_comm.1 ist_101, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1, c', fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, invariant_pair_approx, v1, -, -, -, R''⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ (exists_square_decomposition_of_quartic _ _ _ t1 j 0).1 b (c'.inv j).1 (c'.inv j).2.2.2 mul_vec_eq_zero_of_det_ne_zero
  obtain ⟨e', tez_100, twm_100, analytic_tensor_entry⟩ := exists_universal_support_polynomial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) H H' φ (φ * φ') J' invariant_pair_approx _ _ _ U' (e i) R' (by
    rwa [show com_124 (φ * φ') = com_124 φ * com_124 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1, tez_100, twm_100, s2.symm ▸ analytic_tensor_entry⟩

end finite_scale_index.bounded_affine_hypersurface_realization
