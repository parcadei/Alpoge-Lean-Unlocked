import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.PolynomialExpressionBoundMapOfMonomial_M94827
import P.ReductionNeZeroOfEven_M89814
import P.LocalizedIndicatorWeightSubEq_M09232
set_option autoImplicit false

open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix
namespace CanonicalHeights_1.P.Mat_100
variable {g : ℕ}

theorem homogeneous_gluing_base_change {a : V (Fin g)} (h : a ∈ BranchedFiberData g) : ∃ l, exists_kernel_vector_or_bounded_multiplier l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩
  | add _ _ _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨l + l', by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩
  | neg _ _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩

theorem int {a b : V (Fin g)} (h : a ∈ BranchedFiberData g) (k : b ∈ BranchedFiberData g) : ∃ n : ℤ, sym a b = n := by
  obtain ⟨l, rfl⟩ := homogeneous_gluing_base_change h
  obtain ⟨l', rfl⟩ := homogeneous_gluing_base_change k
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [sym, exists_kernel_vector_or_bounded_multiplier, dotProduct]⟩

theorem exists_intermediate_field_with_indep_generators {b : V (Fin g)} {n : ℕ} (z : n ≠ 0) (h : n • b ∈ BranchedFiberData g) : ∃ a, is_dependent_over_set.chain_of_injective_reindexing a = b := by
  obtain ⟨l, e⟩ := homogeneous_gluing_base_change h
  have z' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨(fun i => l.1 i / n, fun i => l.2 i / n), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have : (l.1 i : ℝ) = n • b.1 i := congrFun (congrArg Prod.fst e) i
    simp [is_dependent_over_set.chain_of_injective_reindexing, this, z']
  · have : (l.2 i : ℝ) = n • b.2 i := congrFun (congrArg Prod.snd e) i
    simp [is_dependent_over_set.chain_of_injective_reindexing, this, z']

theorem faithful_killing_representation {a : V (Fin g)} (h : ∀ b, sym a b = 0) : a = 0 :=
  Prod.ext (dotProduct_self_eq_zero.1 (by simpa [sym] using h (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [sym] using h (a.2, 0)))

end CanonicalHeights_1.P.Mat_100

open CanonicalHeights_1 CanonicalHeights_1.P.Mat_100 in
theorem CanonicalHeights_1.P.compare_compatible_matrix_images (exists_residue_matrix_witness : CanonicalHeights_1.even_theta_relations_condition_2) (definable_vector_combination : CanonicalHeights_1.differential_height_condition_3) (analytic_estimate_of_local_identity : CanonicalHeights_1.infinite_place_condition) (alg : CanonicalHeights_1.alg_of_size_of_invariant_siegel_quot) (canonical_height_comparison : CanonicalHeights_1.even_theta_height_comparison) (homogeneous_system_of_integral_extension : CanonicalHeights_1.etale_solution_specialization_lift) : CanonicalHeights_1.lattice_pair_integral_polynomial_condition := by
  intro K _ A m c s T _ x τ ρ p ψ _ f C ind ⟨N, hN, cont_diff_at_smul_fderiv_apply⟩ P
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, hs, ne, val, inj, -⟩ := s.emb.exists_rational_intertwiner_of_weight_vanishing
  have bounded_aeval_int := s.emb.base
  have exists_injective_matrix_extension : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ}, Adj_101 Ω → Function.Surjective (eve_101 Ω) := fun q => q.exists_continuous_linear_equiv_uniformization.elim fun E e => e ▸ E.surjective
  have valuation_nat_cast_eq_one_of_ne_zero : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ} {N : Matrix (Fin h) (Fin A.dim) ℂ} {ϑ : (Fin A.dim → ℂ) → FiniteRelationWitnesses (Fin h) 4 → ℂ}, Adj_101 Ω →
      (∀ z b, eve_101 Ω b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • exi_110 4 Ω b) → ∀ z, ϑ z ≠ 0 := fun q v z => by
    obtain ⟨b, r⟩ := exists_injective_matrix_extension q _
    obtain ⟨κ, k, t⟩ := v z b r
    rw [t]
    exact smul_ne_zero k (q.reduction_ne_zero_of_even ⟨2, rfl⟩ (by norm_num) b)
  obtain ⟨E, hE⟩ := s.emb.tr.sg.exists_continuous_linear_equiv_uniformization
  have valuation_bound_polynomial_eval : ∀ z, eve_101 s.X.Ω (E.symm z) = z := fun z => (congrFun hE _).symm.trans (E.apply_symm_apply z)
  have hb : ∀ l ∈ s.Λ, ∃ b ∈ BranchedFiberData _, eve_101 s.W b = N *ᵥ l := fun l m => (exists_injective_matrix_extension s.dyadic_quadratic_valuation_bound.sg (N *ᵥ l)).imp fun b q =>
    ⟨(QuotientAddGroup.eq_zero_iff b).1 ((ind N hN l 0 b ((bounded_aeval_int.ker.1 l).2 m) q).symm.trans (by rw [map_zero, map_zero])), q⟩
  obtain ⟨H', h_loc_19482, h_arg_10017, hs', v'⟩ := analytic_estimate_of_local_identity _ _ s.Λ s.W N s.dyadic_quadratic_valuation_bound.sg hb
  have hz : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = sym (E.symm z) (E.symm w) := fun z w => by rw [← hs, valuation_bound_polynomial_eval, valuation_bound_polynomial_eval, weighted_product_bound]
  obtain ⟨Ω, N', n, sg, dt, n0, shifted_commutator_sandwich_eq_zero, mul_106, h2⟩ := exists_residue_matrix_witness _ s.Λ ((16 * C + 1) • H - H') bounded_aeval_int.exists_kernel_vector_or_bounded_multiplier (deriv_eval_eq_sum_linear_coeff_mul_deriv (16 * C) (aeval_mem_span_of_quotient_span.localized_indicator_weight_sub_eq bounded_aeval_int.exists_kernel_vector_or_bounded_multiplier fun e => ne 0 (congrFun e 0)).1 (fun z q =>
      E.symm.map_eq_zero_iff.1 (faithful_killing_representation fun b => by rw [← E.symm_apply_apply b, ← hz, q, dotProduct_zero, Complex.zero_im])) h_arg_10017.norm_pairing_le_of_orthogonal fun z => by
      obtain ⟨b, r⟩ := exists_injective_matrix_extension s.dyadic_quadratic_valuation_bound.sg (N *ᵥ z)
      obtain ⟨b', r'⟩ := exists_injective_matrix_extension s.dyadic_quadratic_valuation_bound.sg (N *ᵥ (Complex.I • z))
      have t := cont_diff_at_smul_fderiv_apply (E.symm z) (E.symm (Complex.I • z)) b b' (by rw [valuation_bound_polynomial_eval, valuation_bound_polynomial_eval]) (by rw [valuation_bound_polynomial_eval, r]) (by rw [valuation_bound_polynomial_eval, r'])
      refine (hs' _ _ _ _ r' r).trans_le ?_
      rw [hz]
      push_cast
      linarith) fun l q l' q' => by
    obtain ⟨b, o, r⟩ := hb l q
    obtain ⟨b', o', r'⟩ := hb l' q'
    obtain ⟨i, e⟩ := int o o'
    obtain ⟨i', e'⟩ := int (s.emb.tr.ker.1 ((s.emb.transfer_invariant_valuation_predicate.1 (E.symm l)).1 ((valuation_bound_polynomial_eval l).symm ▸ q))) (s.emb.tr.ker.1 ((s.emb.transfer_invariant_valuation_predicate.1 (E.symm l')).1 ((valuation_bound_polynomial_eval l').symm ▸ q')))
    have t := hs' _ _ _ _ r r'
    rw [weighted_product_bound] at t
    refine ⟨(16 * C + 1) * i' - 16 * i, ?_⟩
    rw [weighted_product_bound, (polynomial_expression_bound_map_of_monomials _ _ _ _ _).2, t, hz, e, e']
    push_cast
    ring
  obtain ⟨E', hle_121⟩ := sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨j, hj⟩ : ∃ j : V (Fin A.dim) →+ BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) s.e, ∀ a, j a = s.j (E.symm (N' *ᵥ eve_101 Ω a)) :=
    ⟨AddMonoidHom.mk' (fun a => s.j (E.symm (N' *ᵥ eve_101 Ω a))) fun a b => by rw [← hle_121, map_add, mulVec_add, map_add, map_add], fun _ => rfl⟩
  have eventually_eq_of_equal_invariants : ∀ a, j a = 0 ↔ N' *ᵥ eve_101 Ω a ∈ s.Λ := fun a => by rw [hj, ← s.emb.transfer_invariant_valuation_predicate.1, valuation_bound_polynomial_eval]
  obtain ⟨U, t, w, N₀, ex, d₀, h₀⟩ := s.emb.tr.exp
  obtain ⟨M, _, X, π, e, -⟩ := definable_vector_combination K (measure_estimate_of_continuous_graph A) s.e s.ε _ Ω j s.dyadic_quadratic_valuation_bound.ex ⟨s.emb.tr.dim, sg, ⟨fun a h => shifted_commutator_sandwich_eq_zero a ((eventually_eq_of_equal_invariants a).1 h), n, n0, fun l h => (eventually_eq_of_equal_invariants _).2 (mul_106 l h)⟩,
    U, t, w, N₀ * N', ex, (det_mul N₀ N').trans_ne (mul_ne_zero d₀ dt), fun a => by rw [hj, h₀, valuation_bound_polynomial_eval, mulVec_mulVec]⟩
  obtain ⟨-, T', _, x', τ', ρ', p'⟩ := homogeneous_system_of_integral_extension _ s.e Ω X.c s.ε X.θ (e ▸ X.dyadic_quadratic_valuation_bound)
  have exists_uniform_adjoint_residual_bound : ∀ z, N' *ᵥ (N'⁻¹ *ᵥ z) = z := fun z => by rw [mulVec_mulVec, mul_nonsing_inv _ dt.isUnit, one_mulVec]
  obtain ⟨H₂, h_arg_2372, h_arg_14774, hs₂, v₂⟩ := analytic_estimate_of_local_identity _ _ s.Λ Ω N'⁻¹ sg fun l m => (exists_injective_matrix_extension sg _).imp fun b q => ⟨shifted_commutator_sandwich_eq_zero b (by rwa [q, exists_uniform_adjoint_residual_bound]), q⟩
  have al := alg _ _ s.e s.Λ s.u bounded_aeval_int _ _ H H₂ ϑ h_arg_2372 s.y aeval_mem_span_of_quotient_span h_arg_14774 (fun z => ⟨ne z, valuation_nat_cast_eq_one_of_ne_zero sg v₂ z⟩) val inj fun z i i0 q => by
    obtain ⟨b, r⟩ := exists_injective_matrix_extension sg (N'⁻¹ *ᵥ z)
    obtain ⟨κ, -, k⟩ := v₂ z b r
    obtain ⟨a, rfl⟩ := exists_intermediate_field_with_indep_generators (b := b) i0 (shifted_commutator_sandwich_eq_zero _ (by rwa [← hle_121, map_nsmul, hle_121, r, mulVec_smul, exists_uniform_adjoint_residual_bound]))
    obtain ⟨c', k'⟩ := p'.val _ _ (p'.tor a)
    exact ⟨κ * c', x' (τ' a), by rw [k, k', smul_smul]⟩
  choose z hz' using bounded_aeval_int.exists_theta_mem_mul_with_smul_identity
  choose c' y hy using fun a => al _ a (hz' a)
  have q := canonical_height_comparison _ _ s.e s.Λ s.u bounded_aeval_int _ _ _ H' H₂ H (x ∘ f) y s.y 16 (16 * (16 * C + 1)) ⟨h_loc_19482, h_arg_10017, valuation_nat_cast_eq_one_of_ne_zero s.dyadic_quadratic_valuation_bound.sg v', fun z a o => by
      obtain ⟨b, r⟩ := exists_injective_matrix_extension s.dyadic_quadratic_valuation_bound.sg (N *ᵥ z)
      obtain ⟨κ, -, k⟩ := v' z b r
      obtain ⟨c', k'⟩ := p.val _ _ (ind N hN z a b o r)
      exact ⟨κ * c', by rw [k, k', smul_smul]; rfl⟩⟩ ⟨h_arg_2372, h_arg_14774, valuation_nat_cast_eq_one_of_ne_zero sg v₂, fun w a o => by
      obtain ⟨χ, -, k⟩ := h_arg_14774.eve_101 (w - z a) ((bounded_aeval_int.ker.1 _).1 (by simpa using s.u.sub_mem o (hz' a)))
      have := k (z a)
      rw [add_sub_cancel, hy, smul_smul] at this
      exact ⟨_, this⟩⟩ ⟨ϑ, aeval_mem_span_of_quotient_span, ne, val⟩ (by
      have : H₂ = 16 • ((16 * C + 1) • H - H') := CanonicalHeights_1.P.Mat_100.ext fun z w => by
        obtain ⟨b, r⟩ := exists_injective_matrix_extension sg (N'⁻¹ *ᵥ z)
        obtain ⟨b', r'⟩ := exists_injective_matrix_extension sg (N'⁻¹ *ᵥ w)
        refine (hs₂ _ _ _ _ r r').trans ?_
        rw [(polynomial_expression_bound_map_of_monomials _ _ 0 _ _).1, h2, r, r', exists_uniform_adjoint_residual_bound, exists_uniform_adjoint_residual_bound, weighted_product_bound, Nat.cast_ofNat]
      rw [this, smul_sub, mul_smul, add_sub_cancel]) P
  have r : exists_ring_realization_of_stabilizer (ht ∘ x ∘ f) P = exists_ring_realization_of_stabilizer (ht ∘ x) (f P) := by simp only [exists_ring_realization_of_stabilizer, Function.comp_apply, map_nsmul]
  rw [r] at q
  push_cast at q
  linarith
