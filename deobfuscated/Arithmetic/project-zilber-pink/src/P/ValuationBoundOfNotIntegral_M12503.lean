import P.BlockMatrixCommutatorEq_M17472
import P.RationalSymplecticTransport_M64438
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ExistsFullRootPresentation_M36729
import P.AlgebraicIndependentOfAdjoinEqTop_M79938

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Complex Finset Lie
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over valuative_differential_condition)
open polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120 RationalLieEmbedding ContainsSpecialLinear_1 valuation_differential_condition_1)
open LT.A (InvariantTensorStabilizer theta_ratio_product_eq mu_conjugate_eq_neg)
variable {Φ Ψ : ℕ → ℕ} {valuation_filtration_piece : ℕ}
theorem valuation_bound_of_not_integral (g : PolynomialMethods.GradedFractionGenerators Φ) (R j k : ℕ) (h : j < k := by omega) : Φ (Φ^[j] R) ≤ Φ^[k] R :=
  (Function.iterate_succ_apply' Φ j R).ge.trans (PolynomialMethods.prime_finset_condition_6.up g R _ _ h)
theorem conjugation_near_identity_bound {x n : ℤ} {a b : ℕ} (v : |x| ≤ a) (w : a + 1 ≤ b) (h : x = n ∨ x = n + 1) : |n| ≤ b := by
  rw [abs_le] at v ⊢
  omega
theorem cocycle_eval_ne_zero {D : IsHypersurfacePresentation} (a : valuative_differential_condition D) {J} (x : J ∈ D.X) : J ≠ 0 := fun z => a.1 (by
  obtain ⟨Y, -, -, e⟩ := (L.lie_norm_bound _ _ J (connectedComponentIn_subset _ _ x)).2.2.2.2.2.1 _
    ((connectedComponentIn_eq x).le (mem_connectedComponentIn D.mem))
  rw [e, z, mulVec_zero])
theorem symplectic_transport_of_graded_generators (g : PolynomialMethods.GradedFractionGenerators Φ) {ι : Type} [Fintype ι] [DecidableEq ι] {D : IsHypersurfacePresentation} {E J m} {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι} {K K' : InvolutionPreservingRepresentation ι}
    {β : Matrix ι (Fin m) ℂ} (h : PolynomialMethods.prime_finset_condition_6.RationalSymplecticTransport valuation_filtration_piece E D J ρ) (b : PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds valuation_filtration_piece β) (k : PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds valuation_filtration_piece K) (k' : PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds valuation_filtration_piece K') (i) :
    PolynomialMethods.prime_finset_condition_6.RationalSymplecticTransport (Φ^[2] valuation_filtration_piece) E D J (![ρ, exists_alg_equiv_of_fixed_values ρ K K'] i) ∧ PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds (Φ^[2] valuation_filtration_piece) (![β, K' * β] i) := by
  have l := PolynomialMethods.prime_finset_condition_6.diagonal_exponent_le_add_one g
  have u := h.mono (PolynomialMethods.prime_finset_condition_6.up g valuation_filtration_piece 0 2)
  exact Fin.forall_fin_two (p := fun i => PolynomialMethods.prime_finset_condition_6.RationalSymplecticTransport (Φ^[2] valuation_filtration_piece) E D J (![ρ, exists_alg_equiv_of_fixed_values ρ K K'] i) ∧ PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds (Φ^[2] valuation_filtration_piece) (![β, K' * β] i)).2
    ⟨⟨u, b.mono (PolynomialMethods.prime_finset_condition_6.up g valuation_filtration_piece 0 2)⟩, ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, fun x => PolynomialMethods.prime_finset_condition_6.weighted_bounds_mul g (PolynomialMethods.prime_finset_condition_6.definable_vector_combination g h.1.1) (h.2.2.2.1.trans (l _)) (k'.mono (l _))
      (PolynomialMethods.prime_finset_condition_6.weighted_bounds_mul g h.1.1 h.2.2.2.1 (h.2.2.2.2 x) k)⟩, (PolynomialMethods.prime_finset_condition_6.weighted_bounds_mul g h.1.1 h.2.2.2.1 k' b).mono (l _)⟩ i
theorem graded_fraction_filtration_bound (g : PolynomialMethods.GradedFractionGenerators Φ) {D : IsHypersurfacePresentation} (a : valuative_differential_condition D) {J m} (x : J ∈ D.X) {ϱ : Fin D.n → transform_compatible m ℚ} {q : ℚ} (s : PolynomialMethods.HeightGrowthBounds D valuation_filtration_piece) (j : PolynomialMethods.prime_finset_condition_6.valuation_tuple_equivalent valuation_filtration_piece J)
    (l : m ≤ valuation_filtration_piece) (r : ∀ k, PolynomialMethods.IteratedIdealBounds valuation_filtration_piece (ϱ k)) (h : ((∑ k, J k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) ^ 2).trace = q * (J ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ J)) {N N' : ℕ} (u : N ≤ valuation_filtration_piece)
    (v : N' ≤ valuation_filtration_piece) : PolynomialMethods.is_dependent_over_set (Φ^[8] valuation_filtration_piece) (q * N / N') := by
  have b := PolynomialMethods.prime_finset_condition_6.contains_special_linear_iterate g s.1
  have w := fun j => PolynomialMethods.prime_finset_condition_6.up g valuation_filtration_piece 0 j
  have n := fun j => (Fintype.card_fin _).trans_le (s.2.1.1.trans (w j))
  have c := fun j => (Fintype.card_fin _).trans_le (l.trans (w j))
  have z := (local_approximation_bound.matrix_pos_def_of_mem x).dotProduct_mulVec_pos (cocycle_eval_ne_zero a x)
  rw [star_trivial, local_approximation_bound.bilinear_form_eq_trace, L.affine_matrix_mul_vec_self, neg_pos] at z
  have X : PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds (Φ valuation_filtration_piece) (∑ k, J k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) := fun p q => by
    rw [Matrix.sum_apply]; exact PolynomialMethods.prime_finset_condition_6.dependent_sum_mul_1 g s.1 (n 0) j fun k => PolynomialMethods.prime_finset_condition_6.dependent_map (Rat.castHom ℝ) (r k p q)
  have t := PolynomialMethods.prime_finset_condition_6.is_dependent_over_set_mul g (b 5) (PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 (PolynomialMethods.prime_finset_condition_6.dependent_finset_sum g (b 2) (s := univ) (c 2) fun p _ => PolynomialMethods.prime_finset_condition_6.weighted_bounds_mul g (b 1) (c 1) X X p p) (valuation_bound_of_not_integral g valuation_filtration_piece 2 5))
    (PolynomialMethods.AckermannBounds_1.dependent_inv (PolynomialMethods.prime_finset_condition_6.dependent_sum_mul_1 g (b 4) (s := univ) (n 4) (j.mono (w 4)) (PolynomialMethods.prime_finset_condition_6.valuation_tuple_equivalent_mul_vec g (b 3) (n 3) (PolynomialMethods.prime_finset_condition_6.weighted_irreducibility_form g ⟨s.1, s.2.1⟩) (j.mono (w 3)))))
  have i : ∀ {N : ℕ} k, N ≤ valuation_filtration_piece → PolynomialMethods.is_dependent_over_set (Φ^[k] valuation_filtration_piece) (N : ℚ) := fun k u => Int.cast_natCast (R := ℚ) _ ▸
    PolynomialMethods.AckermannBounds_1.exists_int_eq_coordinate ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 (u.trans (w k)))) (PolynomialMethods.prime_finset_condition_6.blm_100 (b k))
  rw [div_eq_mul_inv]
  refine PolynomialMethods.prime_finset_condition_6.is_dependent_over_set_mul (F := Φ) g (b 7) (PolynomialMethods.prime_finset_condition_6.is_dependent_over_set_mul (F := Φ) g (b 6) (PolynomialMethods.prime_finset_condition_6.dependent_of_injective_map (Rat.castHom ℝ) Rat.cast_injective ?_) (i 6 u)) (PolynomialMethods.AckermannBounds_1.dependent_inv (i 7 v))
  rw [show Rat.castHom ℝ q = _ from (eq_mul_inv_iff_mul_eq₀ z.ne).2 h.symm, sq]
  exact t
theorem exists_bounded_lie_filtration (g : PolynomialMethods.GradedFractionGenerators Φ) (pj : PolynomialMethods.prime_finset_condition_6.is_admissible_sequence Φ) (mv : PolynomialMethods.prime_finset_condition_6.valuation_subring_extension_condition Φ) (tb : minimal_polynomial_field_condition) {D : IsHypersurfacePresentation} (a : valuative_differential_condition D) (b : PolynomialMethods.prime_finset_condition_6.valuation_differential_condition_1 valuation_filtration_piece D) : ∃ J ∈ D.X,
    ∃ (E : BoundedLieFiltration) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : ComplexVectorPairData D.L J E A ⊤), complex_matrix_function_condition E ∧ P.Full_1 ∧ PolynomialMethods.prime_finset_condition_6.GermExpressionBound (Φ^[2] valuation_filtration_piece) P ∧ r ≤ valuation_filtration_piece ∧
      RootEnumerationCertificate A (Set.range P.μ) := by
  classical
  obtain ⟨sd, J, x, E, r, A, P, cm, F, auxiliary_polynomial_substitution_1, r2, sp⟩ := b
  obtain ⟨weighted_product_pos_and_bound, -, -, sj⟩ := pj D valuation_filtration_piece J E r A ⊤ P ⟨sd.1, sd.2.1⟩ x cm sp
  replace sp := sp.mono (PolynomialMethods.prime_finset_condition_6.diagonal_exponent_le_add_one g valuation_filtration_piece)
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
  obtain ⟨J', y, P', F', m, h_exists_141, -⟩ := mv ⟨_, _, J, x'⟩ E r _ (reindex_sum_matrix P e) (Φ valuation_filtration_piece) (PolynomialMethods.prime_finset_condition_6.height_growth_bounds_iff.2 ⟨.mono (PolynomialMethods.prime_finset_condition_6.diagonal_exponent_le_add_one g valuation_filtration_piece) ⟨sd.1, sd.2.1⟩,
    sj L.mem_derivation_residue_set_top⟩) cm ⟨sp.1, fun i => sp.2 _⟩ (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (complex_parameter_condition_1 _ · _) (neg_neg _)).mp (Top.U.lie_constraints_neg (h _ (polynomial_family_relation_of_det_bound σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, mu_conjugate_eq_neg P k]
  refine ⟨J', commute_ad.ge y, E, r, _, P', cm, F', h_exists_141, weighted_product_pos_and_bound.trans sd.2.1.1, m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, polynomial_family_relation_of_det_bound σ k, (neg_neg _).symm⟩]
theorem dimension_bound_of_graded_generators (ge : PolynomialMethods.prime_finset_condition_6.domain_vector_condition Φ Ψ) (tb : minimal_polynomial_field_condition) (lv : CanonicalHeights_1) (cut : polynomial_degree_condition_11) (prime_polynomial_of_degree_bound : even_theta_prime_condition) (scale_constraint_of_fiber_hypotheses : minimal_polynomial_extension_condition) (gen : product_locus_dimension_bound_1) (h_arg_3204 : PolynomialMethods.prime_finset_condition_6.is_admissible_sequence Φ) (mv : PolynomialMethods.prime_finset_condition_6.valuation_subring_extension_condition Φ)
    (valuation_condition_of_domain_vector : PolynomialMethods.prime_finset_condition_6.residue_specialization_mem_principle Φ) (eventually_exists_algebraic_model : PolynomialMethods.prime_finset_condition_6.weighted_column_valuation_pullback Φ) (psi : PolynomialMethods.prime_finset_condition_6.sized_presentation_condition Φ) (quasiperiodic_lift_of_embedding_data : PolynomialMethods.prime_finset_condition_6.signed_cartan_span_certificate_condition Φ) (h_arg_2563 : PolynomialMethods.prime_finset_condition_6.valuation_bound_apply_pair Φ) (sub : PolynomialMethods.prime_finset_condition_6.matrix_action_bound Φ) (exists_universal_support_polynomial : PolynomialMethods.prime_finset_condition_6.parabolic_automorphism_condition_1 Φ) : PolynomialMethods.prime_finset_condition_6.matrix_extension_hypothesis Ψ := by
  intro D valuation_filtration_piece h_loc_14320 hecke_transform pS
  classical
  have transfer_invariant_valuation_predicate := ge.1
  have map_polynomial_coefficients_2 := pS.padic_complex_valuation_partial_deriv
  have bilinear_operation_bound := PolynomialMethods.prime_finset_condition_6.contains_special_linear_iterate transfer_invariant_valuation_predicate pS.1.1
  have ex := fun j (l : j < 99) => (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece j 99 l).trans (ge.valuation_le_aeval_pow valuation_filtration_piece 99)
  obtain ⟨J, blo_104, E, r, A, P, cm, F, sp, rR, ϖ, s, col, I', β₀, π, t⟩ := exists_bounded_lie_filtration transfer_invariant_valuation_predicate h_arg_3204 mv tb h_loc_14320 pS
  replace rR := fun j => rR.trans (PolynomialMethods.prime_finset_condition_6.up transfer_invariant_valuation_predicate valuation_filtration_piece 0 j)
  obtain ⟨sc, ope_100, -⟩ := valuation_condition_of_domain_vector r A ϖ s col E 1 0 t.ws (fun i => ⟨one_mem _, by simp⟩) (fun _ _ _ => by simp) _ (bilinear_operation_bound 2) (rR 2)
  replace sc := fun j (l : 2 < j) => sc.trans (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 2 j l)
  obtain ⟨o, N₀, is_compatible_lie_extension, ho⟩ := t.pr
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
  have nb : ∀ σ, |n σ| ≤ (Φ^[4] valuation_filtration_piece : ℕ) := fun σ => by
    obtain ⟨q, u⟩ := card_pos.1 (is_compatible_lie_extension.trans_eq (ho 0).2.symm)
    have := power_growth_estimate_of_le_pow 0 σ ⟨q, (mem_filter.1 u).1⟩ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 u).2.1⟩)
    have k := Top.U.box P (connectedComponentIn_subset _ _ blo_104) σ
    have v : |q ⬝ᵥ P.μ σ| ≤ _ := fib_100.bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (b := 1) (ope_100 q (mem_filter.1 u).1) fun i => abs_le.2 ⟨k.1 i, k.2 i⟩
    have w := (PolynomialMethods.NumberFieldPolynomials_5.ad (bilinear_operation_bound 3) (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (bilinear_operation_bound 3) (j := 0) (rR 3) ((mul_one _).trans_le (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 2 3))) (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (bilinear_operation_bound 3) (a := 1) (by decide))).trans
      ((PolynomialMethods.prime_finset_condition_6.graded_fraction_bound_1 transfer_invariant_valuation_predicate _).trans (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 3 4))
    exact conjugation_near_identity_bound v w this
  obtain ⟨η, hη, ρ, m, mem_theta_addition_law_iff, β, ϱ, ψ, a, z, M, derivation_residue_set, sh, sβ, h_loc_3817, uniform_bound_self_adjoint_integral_matrix, sz⟩ := quasiperiodic_lift_of_embedding_data D _ J E r A P ϖ s col n (PolynomialMethods.prime_finset_condition_6.height_growth_bounds_mono_2 (PolynomialMethods.prime_finset_condition_6.up transfer_invariant_valuation_predicate valuation_filtration_piece 0 4) pS.1)
    (sp.mono (PolynomialMethods.prime_finset_condition_6.up transfer_invariant_valuation_predicate valuation_filtration_piece 2 4)) (sc 4 (by decide)) (fun p u i => (ope_100 p u i).trans (Int.ofNat_le.2 (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 2 4))) nb blo_104 cm F t.ws n1
  replace mem_theta_addition_law_iff := fun j (l : 4 < j) => mem_theta_addition_law_iff.trans (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 4 j l)
  have cs := fun j (l : 2 < j) => (Fintype.card_coe s).trans_le (sc j l)
  have norm_sq_mul_pow_le_sum_of_squares := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, exists_square_decomposition_of_quartic⟩ := lv r A ϖ s col E η P.μ t.ws hη norm_sq_mul_pow_le_sum_of_squares
  have adjoin_image_eq_top_of_base_change := fun j => (valuation_condition_of_domain_vector r A ϖ s col E η P.μ t.ws hη norm_sq_mul_pow_le_sum_of_squares _ (bilinear_operation_bound j) (rR j)).2.2
  replace eventually_exists_algebraic_model := fun I I' β π => eventually_exists_algebraic_model r A ϖ s col E η P.μ t.ws hη norm_sq_mul_pow_le_sum_of_squares _ I I' β π (bilinear_operation_bound 5) (rR 5) (sc 5 (by decide)) (sh.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 4 5))
  replace psi := psi r A ϖ s col E η P.μ t.ws hη norm_sq_mul_pow_le_sum_of_squares
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : InvolutionPreservingRepresentation s), PadicComplexRealization J E h ν (local_number_field_estimate A ϖ s col univ) ρ β ϱ ψ a z n →
      WeightedUnitaryPair E h ν (local_number_field_estimate A ϖ s col univ) K K' → ∀ i, PadicComplexRealization J E h ν (local_number_field_estimate A ϖ s col univ) (![ρ, exists_alg_equiv_of_fixed_values ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (prime_polynomial_of_degree_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', extend_matrix_subspace, h_arg_9888, shifted_commutator_sandwich_eq_zero, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := eventually_exists_algebraic_model univ I' β₀ π t.matrix_reduction_of_auxiliary_bounds
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.sum_mul_vec_smul.1).2 _ _ K K' (fun i => (exists_square_decomposition_of_quartic _ _ _ t.matrix_reduction_of_auxiliary_bounds i (π i)).1) (shifted_commutator_sandwich_eq_zero _ subset_rfl) ad_mul_vec_eq_inclusion_mul_ad_mul_projection h_loc_14320 hecke_transform map_polynomial_coefficients_2
  have entrywise_finite_place_sum := two ρ β K K' M (shifted_commutator_sandwich_eq_zero _ subset_rfl)
  have ad : ∀ i, period_map_absolute_value_bound (![ρ, exists_alg_equiv_of_fixed_values ρ K K'] i) (valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (prime_polynomial_of_degree_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (entrywise_finite_place_sum i)).2.1 (weighted_derivative_sequence (bounded_lattice_pairs_of_mem s (I' i) (π i))) fun p q => by
    rw [weighted_derivative_sequence, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have s2 := fun i => (symplectic_transport_of_graded_generators transfer_invariant_valuation_predicate (derivation_residue_set.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 4 6)) (sβ.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 4 6)) (extend_matrix_subspace.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 5 6)) (h_arg_9888.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 5 6)) i).imp
    (PolynomialMethods.prime_finset_condition_6.RationalSymplecticTransport.mono (Function.iterate_add_apply Φ 2 6 valuation_filtration_piece).ge) (PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (Function.iterate_add_apply Φ 2 6 valuation_filtration_piece).ge)
  have h_loc_25120 := fun k => h_arg_2563.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (bilinear_operation_bound 5) (cs 5 (by decide)) (mem_theta_addition_law_iff 5 (by decide)) (sβ.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 4 5))
    ((derivation_residue_set.2.2.2.2 k).mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 4 5)) (M.lie_representation_of_adjoint_generation k)
  have p1 := fun i => scale_constraint_of_fiber_hypotheses _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (entrywise_finite_place_sum i) _ _ _ _ N₀ _ (exists_square_decomposition_of_quartic _ _ _ t.matrix_reduction_of_auxiliary_bounds i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (power_growth_estimate_of_le_pow i) ((ho i).2 ▸ (exists_square_decomposition_of_quartic _ _ _ t.matrix_reduction_of_auxiliary_bounds i (π i)).2 o (ho i).1)
  obtain ⟨-, -, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := prime_polynomial_of_degree_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (shifted_commutator_sandwich_eq_zero _ subset_rfl) (scaled_product_le_scaled_sq col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.scaled_mul_mem_filtration
  have exists_symplectic_action_with_shift : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.definable_exists_bounded_degree o).imp fun _ => mem_filter.2)
  have sq := graded_fraction_filtration_bound transfer_invariant_valuation_predicate h_loc_14320 blo_104 (PolynomialMethods.prime_finset_condition_6.height_growth_bounds_mono_2 (PolynomialMethods.prime_finset_condition_6.up transfer_invariant_valuation_predicate valuation_filtration_piece 0 6) pS.1) (derivation_residue_set.2.1.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 4 6)) (mem_theta_addition_law_iff 6 (by decide)) (fun k => PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 5 6) (h_loc_25120 k))
    (trace_square_eq_scalar_form hq J) ((ho 0).2.ge.trans ((card_filter_le _ _).trans (sc 6 (by decide)))) ((card_filter_le s fun m => wt A ϖ m o = 1).trans (sc 6 (by decide)))
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 exists_symplectic_action_with_shift sq
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, aeval_eq_zero_iff_of_prime_relation (τ i) y = y → ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (τ i) v = v →
      ((∑ k, v k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 mem_subfield_of_algebraic_sequence v triple_sub_one_mul_eq_zero u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 mem_subfield_of_algebraic_sequence).2 v triple_sub_one_mul_eq_zero u4), trace_square_eq_scalar_form hq]
    push_cast
    ring⟩
  suffices S : ∀ i, ∃ H φ c y' t', PolynomialMethods.prime_finset_condition_6.presentation_transform_compatible (Ψ valuation_filtration_piece) D (τ i) H φ c ∧ PolynomialMethods.prime_finset_condition_6.matrix_pair_coordinate_condition (Ψ valuation_filtration_piece) H y' t' ∧ ∀ j, ∃ H' φ' c' e', PolynomialMethods.prime_finset_condition_6.presentation_transform_compatible (Ψ valuation_filtration_piece) H (t' j) H' φ' c' ∧
      e' * e i = e' ∧ (∀ b ∈ com_120 ϱ a φ, b * com_124 e' = com_124 e' * b) ∧ PolynomialMethods.prime_finset_condition_6.compatible_coordinate_embedding (Ψ valuation_filtration_piece) ϱ ψ a (aeval_eq_zero_iff_of_prime_relation φ y' + c) (φ * φ') e' from
   ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨⟨⟨c, ⟨⟨bracket_quadratic_form_le, definable_formula_exists_arrays, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, blo_104, fun i => (c.inv i).2.2.2, c.tr⟩, eva_104⟩, definable_exists_finite_coefficient_data,
    fun i => (p1 i).2.1, g2, fun i => let ⟨H, φ, c, y', t', a, b, d⟩ := S i
      ⟨H, φ, c, y', t', a.1, b.1, fun j => let ⟨H', φ', c', e', u, v, w, x⟩ := d j; ⟨H', φ', c', e', u.1, v, w, x.1⟩⟩⟩,
    c, pS.mono (ge.valuation_le_aeval_pow valuation_filtration_piece 0), derivation_residue_set.2.1.mono (ex 4 (by decide)), fun i => PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (ex 8 (by decide)) (h_arg_2563.1 _ _ _ _ _ _ _ _ (entrywise_finite_place_sum i).sum_mul_vec_smul.1 _ _ _ (s2 i).1 (ad i))⟩,
    ⟨(mem_theta_addition_law_iff 5 (by decide)).trans (ge.valuation_le_aeval_pow valuation_filtration_piece 5), fun k => PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (ex 5 (by decide)) (h_loc_25120 k), PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (ex 4 (by decide)) h_loc_3817, PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (ex 4 (by decide)) uniform_bound_self_adjoint_integral_matrix, sz.mono (ex 4 (by decide)), fun i =>
      PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (ex 8 (by decide)) (h_arg_2563.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (entrywise_finite_place_sum i) _ _ _ (bilinear_operation_bound 8) (cs 8 (by decide)) (mem_theta_addition_law_iff 8 (by decide)) (s2 i).2 (fun p q => by
        rw [weighted_derivative_sequence, diagonal_apply]
        split_ifs
        exacts [PolynomialMethods.prime_finset_condition_6.eq_one_iff_eventually_eq_one (bilinear_operation_bound 8), PolynomialMethods.AckermannBounds_1.zero_is_dependent (PolynomialMethods.prime_finset_condition_6.blm_100 (bilinear_operation_bound 8)), PolynomialMethods.AckermannBounds_1.zero_is_dependent (PolynomialMethods.prime_finset_condition_6.blm_100 (bilinear_operation_bound 8))]) (he i))⟩, S⟩, normal_level_polynomial_bound, _, pr.1,
    PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 sq ((Function.iterate_add_apply Φ 8 6 valuation_filtration_piece).ge.trans (ge.valuation_le_aeval_pow valuation_filtration_piece 14)), pr.2⟩
  intro i
  have lv := (exists_square_decomposition_of_quartic _ _ _ t.matrix_reduction_of_auxiliary_bounds i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, R, packing_parameter_bound_1⟩ := sub _ _ _ _ _ _ _ _ (entrywise_finite_place_sum i).sum_mul_vec_smul.1 _ _ _ _ (s2 i).1 lv (adjoin_image_eq_top_of_base_change 8 _ _ _ t.matrix_reduction_of_auxiliary_bounds i) (ad i) (c.inv i).1 (c.inv i).2.2.2 hecke_transform
  obtain ⟨k, g, β', t1, t2⟩ := t.split_frame_polynomial_bound i
  obtain ⟨G, G', product_coordinate_model_of_automorphic_norm, h_arg_1253, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := eventually_exists_algebraic_model _ _ β' 0 t1
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', exi_122, evr_100⟩ := mem_subfield_of_algebraic_sequence _ _ G G' (fun j => (exists_square_decomposition_of_quartic _ _ _ t1 j 0).1) (shifted_commutator_sandwich_eq_zero _ subset_rfl) ad_mul_vec_eq_inclusion_mul_ad_mul_projection s1.1.hom.1 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos.padic_complex_valuation_partial_deriv
  obtain ⟨U', un⟩ := psi _ _ _ _ g (bilinear_operation_bound 11) (sc 11 (by decide)) (le_trans (by
    simpa using Fintype.card_le_of_injective g fun u v e => by_contra fun d => by
      have := congrFun (congrFun t2.operator_relations_of_anticommutation.1 u) v
      rw [submatrix_apply, e, t.ws.two, CartanMatrix.A, of_apply, if_neg d] at this
      split_ifs at this <;> omega) (rR 11)) t2 (t1.sub 0).2
  rw [← Function.iterate_succ_apply' Φ] at un
  have det_102 := fun j => (symplectic_transport_of_graded_generators transfer_invariant_valuation_predicate (packing_parameter_bound_1.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 8 10)) ((s2 i).2.mono (PolynomialMethods.prime_finset_condition_6.up transfer_invariant_valuation_predicate valuation_filtration_piece 8 10)) (product_coordinate_model_of_automorphic_norm.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 5 10))
    (h_arg_1253.mono (valuation_bound_of_not_integral transfer_invariant_valuation_predicate valuation_filtration_piece 5 10)) j).imp (PolynomialMethods.prime_finset_condition_6.RationalSymplecticTransport.mono (Function.iterate_add_apply Φ 2 10 valuation_filtration_piece).ge) (PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (Function.iterate_add_apply Φ 2 10 valuation_filtration_piece).ge)
  have M' := two _ _ G G' (entrywise_finite_place_sum i) (shifted_commutator_sandwich_eq_zero _ (subset_univ _))
  have lie_bracket_eq_zero_of_ne := he i
  generalize ![ρ, exists_alg_equiv_of_fixed_values ρ K K'] i = ρ at M' R u1 exi_122 evr_100 packing_parameter_bound_1 det_102
  generalize ![β, K' * β] i = β at M' lie_bracket_eq_zero_of_ne det_102
  have dominates_ackermann_of_graded_generators : ∀ j, PolynomialMethods.prime_finset_condition_6.RationalSymplecticTransport (Φ^[12] valuation_filtration_piece) E H J' (![ρ, exists_alg_equiv_of_fixed_values ρ G G'] j ∘ₗ (com_124 φ).mulVecLin) := Fin.forall_fin_two.2 ⟨(det_102 0).1, (det_102 1).1⟩
  have all : ∀ j, HermitianLieRepresentation H J' E h ν (local_number_field_estimate A ϖ s col (I' i)) (![ρ, exists_alg_equiv_of_fixed_values ρ G G'] j ∘ₗ (com_124 φ).mulVecLin) ∧ period_map_absolute_value_bound (![ρ, exists_alg_equiv_of_fixed_values ρ G G'] j ∘ₗ
      (com_124 φ).mulVecLin) (valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (univ.image g) 0)) (τ' j) ∧ derivation_order_submodule (![β, G' * β] j) (weighted_derivative_sequence (bounded_lattice_pairs_of_mem s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, exi_122, lie_bracket_eq_zero_of_ne⟩, u1 G G' (shifted_commutator_sandwich_eq_zero _ subset_rfl), evr_100, ?_⟩
    have ist_101 := (shifted_commutator_sandwich_eq_zero _ subset_rfl).inv.1
    show G' * β * com_124 (e i) = weighted_derivative_sequence (bounded_lattice_pairs_of_mem s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * com_124 (e i) = _ from lie_bracket_eq_zero_of_ne, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← ist_101, ← mul_assoc, mul_assoc G', mul_106 _ lv.cont_diff_at_smul_fderiv_apply.2.2, ← mul_assoc,
      mul_eq_one_comm.1 ist_101, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1.mono (ex 8 (by decide)), ⟨c', determinant_product_equations_of_pos.mono (ex 8 (by decide)), packing_parameter_bound_1.2.1.mono (ex 8 (by decide)), fun j => PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (ex 12 (by decide))
    (h_arg_2563.1 _ _ _ _ _ _ _ _ (all j).1 _ _ _ (dominates_ackermann_of_graded_generators j) (all j).2.1)⟩, fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, invariant_pair_approx, v1, -, -, -, R'', -⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ _ (dominates_ackermann_of_graded_generators j) (exists_square_decomposition_of_quartic _ _ _ t1 j 0).1 (adjoin_image_eq_top_of_base_change 12 _ _ _ t1 j) b (c'.inv j).1 (c'.inv j).2.2.2 mul_vec_eq_zero_of_det_ne_zero
  obtain ⟨e', tez_100, twm_100, analytic_tensor_entry⟩ := exists_universal_support_polynomial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) _ H H' φ (φ * φ') J' invariant_pair_approx _ _ _ U' (e i) (bilinear_operation_bound 12) (cs 12 (by decide)) (mem_theta_addition_law_iff 12 (by decide)) (det_102 j).2 R' (by
    rwa [show com_124 (φ * φ') = com_124 φ * com_124 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1.mono (ex 12 (by decide)), tez_100, twm_100, s2'.symm ▸ analytic_tensor_entry.mono (ex 12 (by decide))⟩
end finite_scale_index.bounded_affine_hypersurface_realization
