import P.ValuationPowDegreeLeOfTotalDegreeLe_M56452

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition ContainsSpecialLinear_1 admissible_real_coordinates)
open fib_100 (conjugate_period_lattice_refl conjugate_period_lattice_of_dvd_1)
open RankedValueSpace.K (weighted_pullback_self_iff mul_inv_eq_one_of_weighted_pullback inv_mul_of_weighted_pullback exists_left_inverse_pullback weighted_pullback_comp weighted_pullback_self mem_congruence_image_iff generated_le_of_subset)
variable {D : IsHypersurfacePresentation} {d M N p j r : ℕ} {α β : transform_compatible D.n ℚ} {γ : matrix_transformation_group D.n} {v : PadicComplexValuation p}
  {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {C : D.LevelIndexedCoordinateFamily} {g η : T.G} {A : Subgroup T.G}

theorem cartier_of_prime_power_pullback (h : WeightedPullbackData D D d α) : ∃ A, int_matrix_to_rat A = (d : ℚ) • α := (weighted_pullback_self_iff.1 h).2.2.2.2.1
theorem bounded_transform_mul (h : bounded_hypersurface_transform D r N α) (h' : bounded_hypersurface_transform D r N β) : bounded_hypersurface_transform D r N (α * β) := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨⟨j', b⟩, k', B, e'⟩ := h'
  obtain ⟨Z, z⟩ := cartier_of_prime_power_pullback a
  refine ⟨⟨j + j', pow_add r j j' ▸ weighted_pullback_comp a b⟩, k + k' + j, r ^ k • (Z * B) + r ^ (k' + j) • A, ?_⟩
  change _ = (N : ℚ) • int_matrix_to_rat _ at e e' ⊢
  rw [map_add, map_nsmul, map_nsmul, map_mul, smul_add, smul_comm (N : ℚ), smul_comm (N : ℚ), ← mul_smul_comm, ← e, ← e', z]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one]
  module
theorem bounded_transform_inv (h : bounded_hypersurface_transform D r N α) : bounded_hypersurface_transform D r N α⁻¹ := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨Z, z⟩ := cartier_of_prime_power_pullback (exists_left_inverse_pullback a)
  refine ⟨⟨j, exists_left_inverse_pullback a⟩, k + j, -(Z * A), ?_⟩
  change _ = (N : ℚ) • int_matrix_to_rat _ at e ⊢
  rw [map_neg, map_mul, smul_neg, ← mul_smul_comm, ← e, z]
  simp only [Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one, inv_mul_of_weighted_pullback a]
  module
theorem bounded_hypersurface_transform_one : bounded_hypersurface_transform D r N 1 := ⟨⟨0, weighted_pullback_self (pow_zero r ▸ one_pos)⟩, 0, 0, by simp⟩
theorem inverse_mul_vec_cancel_1 (h : WeightedPullbackData D D d α) (x : complex_coordinate_condition D.n ℚ) : α⁻¹ *ᵥ α *ᵥ x = x := by rw [mulVec_mulVec, inv_mul_of_weighted_pullback h, one_mulVec]
theorem transfer_invariant_valuation_predicate (o : ProjectiveRealization T D) (P : transform_compatible D.n ℚ → Prop) (a : P 1) (b : ∀ α β, P α → P β → P (α * β)) (c : ∀ α, P α → P α⁻¹) : ∃ Δ, GradedFractionGenerators o P Δ :=
  ⟨⟨⟨⟨{g | P (o.mat g)}, fun h k => (congrArg P (map_mul o.mat _ _)).mpr (b _ _ h k)⟩, (congrArg P (map_one o.mat)).mpr a⟩,
    fun h => (congrArg P (inv_mem_atlas_of_nonzero_value o.mat _)).mpr (c _ h)⟩, fun _ => Iff.rfl⟩
theorem valuation_algebra_realization (p0 : p ≠ 0) (h : WeightedPullbackData D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ exists_simple_lie_algebra_realization o (valuation_level_subgroup v D (M * d ^ 2) j)) :
    η⁻¹ * g * η ∈ exists_simple_lie_algebra_realization o (valuation_level_subgroup v D M j) := by
  obtain ⟨δ, u, e⟩ := a
  exact (matrix_representation_mul p0 h c u).imp fun γ w => ⟨w.1, by rw [map_mul, map_mul, inv_mem_atlas_of_nonzero_value, e, w.2]⟩
theorem local_parameter_lie_realization (p0 : p ≠ 0) (h : WeightedPullbackData D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ exists_simple_lie_algebra_realization o (valuation_level_subgroup v D (M * d ^ 2) j)) :
    η * g * η⁻¹ ∈ exists_simple_lie_algebra_realization o (valuation_level_subgroup v D M j) := by
  simpa only [inv_inv] using valuation_algebra_realization (η := η⁻¹) p0 (inv_mem_atlas_of_nonzero_value o.mat η ▸ exists_left_inverse_pullback h) c a
theorem product_realization_bound (is : Is o 1 C M m) (M0 : 0 < M) (hp : p.Prime) (c : N.Coprime p) : Ari_100 m (exists_simple_lie_algebra_realization o (valuation_level_subgroup v D (M * N) j)) :=
  ⟨(o.op _).2 ⟨_, Nat.mul_pos (Nat.mul_pos M0 (Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using c))) (pow_pos hp.pos j),
    fun _ γ a e => ⟨γ, valuation_polynomial_estimate_of_field_hypotheses a, e⟩⟩, fun _ ⟨γ, a, e⟩ => (recursive_weight_bound is).2 ⟨γ, generated_le_of_subset (Dvd.intro _ rfl) a.1, e⟩,
    ⟨fun n a g => let ⟨_, b, e⟩ := (recursive_weight_bound is).1 g.2
      local_parameter_lie_realization (η := g.1) (g := n.1) hp.ne_zero (e ▸ weighted_pullback_of_level_mem b) (Nat.coprime_one_left p) (by rwa [one_pow, mul_one])⟩⟩
theorem fix_of_centralizes_domain (C : D.LevelIndexedCoordinateFamily) (h : γ ∈ D.norm_kronecker_eq_mul 3) {a : complex_coordinate_condition D.n ℚ} (k : ∀ y ∈ D.X, fib_100.centralizes_rational_vector D y a) : exists_factorial_unit_threshold_of_std γ *ᵥ a = a := by
  obtain ⟨d, d0, A, e⟩ := SiegelGeometry.scaled_corrections_mem_valuation_subring.exists_common_matrix_denominator a
  replace e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = (d : ℚ) • a := funext fun i => (e i).symm
  have w := (C.wf _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => conjugate_period_lattice_refl⟩)).2.2.2.2
  have : γ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((w (((γ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x u => by
      rw [show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A) = (d : ℝ) • cartier_operator_of_perfect_field a from funext fun i => by simp [e, cartier_operator_of_perfect_field], mulVec_smul, k x u, smul_zero]) i)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))
  have := congrArg prime_dvd_of_deriv_eq_zero_of_residue_eq_zero this
  rw [fib_100.int_mul_vec_cast_rat, e, mulVec_smul] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') this
theorem valuation_condition_and_inv (partial_derivative_relations : repeated_block_matrix) {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} (b : ContainsSpecialLinear_1 D c 𝔱) : EventuallyRingHom fun _ v => ∀ δ, SelfAdjointLieProjection v c 𝔱 δ → valuation_subring_transform_condition v.V δ ∧ valuation_subring_transform_condition v.V δ⁻¹ := by
  obtain ⟨-, -, e, al, he⟩ := partial_derivative_relations D c 𝔱 b
  let E : transform_compatible D.n Alg_100 := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap Alg_100 ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap Alg_100 ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap Alg_100 ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • block_mem_lie_algebra_iff c ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := Submodule.smul_mem _ _
    (L.mem_cell_iff_scaled_bounds.2 fun φ => L.mem_real_span_of_rational_duals.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine valuation_prime_mono (valuation_property_and (eventual_valuation_forall_1 fun q : _ × _ => algebraic_eventually_mem_valuation_ring (al q.1 q.2))
    (eventual_valuation_forall_1 fun q : _ × _ => algebraic_eventually_mem_valuation_ring (mem_algebraicClosure_iff.1 (E⁻¹ q.1 q.2).2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (exists_ring_realization_of_stabilizer δ) (parabolic_lie_automorphism_transform hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (exists_ring_realization_of_stabilizer δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (coordinate_lift_mul_vec δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : transform_compatible D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, exists_ring_realization_of_stabilizer β *ᵥ e k = l • e k) → valuation_subring_transform_condition V β := fun β h x summand_witt_lift dot_product_ad_eq i => by
    obtain ⟨a, measure_estimate_of_continuous_graph, rfl⟩ : ∃ a : complex_coordinate_condition D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap Alg_100 ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (summand_witt_lift t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.ad_smul_of_comm_ring, smul_mulVec]; exact (congrArg _ (dot_product_ad_eq c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (measure_estimate_of_continuous_graph k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, stabilizer_matrix_inverse_action (inv_mul_of_weighted_pullback hk)]

theorem polynomial_valuation_of_period (partial_derivative_relations : repeated_block_matrix) (exists_common_period_mod_ideal : polynomial_support_condition_6) : kernel_vector_polynomial_valuation_condition := fun D C M T o m M0 lie_word_functional_list is => by
  refine ⟨fun r N U => ?_, valuation_prime_mono (eventually_mem_of_pos D.n M0) fun p V hp _ al lt N j c => ⟨exists_simple_lie_algebra_realization o (valuation_level_subgroup ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    product_realization_bound is M0 hp c, ?_, fun d η A' cd h l g a => local_parameter_lie_realization hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      valuation_prime_mono (valuation_property_and (valuation_condition_and_inv partial_derivative_relations b) (eventually_coprime_primes M0)) fun p V hp _ ⟨coordinate_evaluation_condition, scaled_observable_family⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := transfer_invariant_valuation_predicate o (bounded_hypersurface_transform D r N) bounded_hypersurface_transform_one (fun _ _ => bounded_transform_mul) fun _ => bounded_transform_inv
    refine (transfer_invariant_valuation_predicate o (bounded_root_transform r N U) ⟨bounded_hypersurface_transform_one, by simp, by simp⟩ (fun α β h k => ⟨bounded_transform_mul h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨bounded_transform_inv h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((inverse_mul_vec_cancel_1 k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (inverse_mul_vec_cancel_1 k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, inverse_mul_vec_cancel_1 k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (inverse_mul_vec_cancel_1 h.1.1.choose_spec x)
  · rintro rfl theta_conjugation_inverse_matrix exists_monic_division_degree_bound
    have l := product_realization_bound (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (exists_simple_lie_algebra_realization o (valuation_level_subgroup ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, h_loc_1047⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (exists_simple_lie_algebra_realization o (valuation_level_subgroup ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p exists_monic_division_degree_bound
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (recursive_weight_bound is).1 g.2
    obtain ⟨e, e1, e2⟩ := valuation_pow_degree_le_of_total_degree_le hp (dependent_mul al theta_conjugation_inverse_matrix) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ conjugate_period_lattice_refl)
    exact e1 (h_loc_1047 ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      valuation_polynomial_estimate_of_field_hypotheses (determinant_fiber_bound_1 (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = exists_simple_lie_algebra_realization o (valuation_level_subgroup ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have legendre_parameter := product_realization_bound (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (recursive_weight_bound is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := exists_common_period_mod_ideal D d _ (arithmetic_function_family_of_intertwining ⟨V, lt⟩ D (M * N) j) hd (fun _ a => generated_le_of_subset (lie_word_functional_list.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, inv_mem_atlas_of_nonzero_value, e, ← mulVec_mulVec, ← mulVec_mulVec, fix_of_centralizes_domain C (generated_le_of_subset lie_word_functional_list hγ)
      (admissible_iff_centralizes_all.1 (coordinate_lift_mul_vec _ a ▸ stabilizer_preserves_admissible (exists_left_inverse_pullback hk) (admissible_iff_centralizes_all.2 k))), mulVec_mulVec, mul_inv_eq_one_of_weighted_pullback hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := coefficient_property_of_finite_expansion legendre_parameter.1 legendre_parameter.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, projection_smul_eq_action w]⟩
  replace w : int_matrix_to_rat γ.1 = (o.mat δ)⁻¹ * int_matrix_to_rat κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = int_matrix_to_rat κ.1 from w, ← inv_mem_atlas_of_nonzero_value, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨determinant_fiber_bound_1 hγ fun a b => ?_, (show pairing_condition_of_abs_det_le γ.1 = _ from w) ▸
    conjugation_by_power hp.ne_zero hk (coordinate_evaluation_condition lt _ ty).1 (coordinate_evaluation_condition lt _ ty).2 (weighted_pullback_of_level_mem hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := cartier_of_prime_power_pullback hk
  obtain ⟨Z', z'⟩ := cartier_of_prime_power_pullback (exists_left_inverse_pullback hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := RankedValueSpace.K.representation_ext (show int_matrix_to_rat _ = int_matrix_to_rat _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      inv_mul_of_weighted_pullback hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((scaled_observable_family.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (exists_entry_sub_one_eq_mul hκ.1 t s).mul_left _).mul_right _

theorem sum_smul_div_pow_mem {V : ValuationSubring ℂ} {f : T.R} (h : f ∈ m.B V A) : IsIntegral (m.A V ⊤) f :=
  (Subring.closure_le (t := (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ a => a.2) h
theorem valuation_bound_of_integrality (ta : admissible_weight.valuative_polynomial_condition) (h2 : admissible_weight.valuation_condition_1) (ideal_condition_of_analytic_extension : differential_height_valuation_condition) (valuation_criterion_of_auxiliary_hypotheses : unit_valuation_locus_realization) (eta_100 : kernel_vector_polynomial_valuation_condition) : mv_polynomial_valuation_criterion := fun D C M T o m M0 lie_word_functional_list is => by
  refine valuation_prime_mono (valuation_property_and (valuation_criterion_of_auxiliary_hypotheses D C M T o m M0 lie_word_functional_list is).2 (eta_100 D C M T o m M0 lie_word_functional_list is).2.1) fun p V _ _ ⟨exists_integral_commutator_expansion, eta_100⟩ lt compatible_lift_of_unit_eval d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := exists_integral_commutator_expansion lt
  obtain ⟨k, hk⟩ : ∃ k, WeightedPullbackData D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := transfer_invariant_valuation_predicate o (fun α => ∃ k, WeightedPullbackData D D (d ^ k) α) ⟨0, weighted_pullback_self (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ weighted_pullback_comp u w⟩) fun _ => .imp fun _ => exists_left_inverse_pullback
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have arithmetic_analytic_parametrization_base_change := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, h_arg_10742⟩ := eta_100 lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, reindex_sigma_of_admissible, -⟩ := eta_100 lt _ 0 (arithmetic_analytic_parametrization_base_change.pow_left 2)
  have exists_unique_adic_variable_lift := al.elim (fun a => ta T m V p G A l (reindex_sigma_of_admissible rfl (is_dependent_over_set_pow (is_dependent_over_set_pow a k) 2))) fun a => a _ A (arithmetic_analytic_parametrization_base_change.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (h_arg_10742 _ η' A arithmetic_analytic_parametrization_base_change hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (h_arg_10742 _ η'⁻¹ A arithmetic_analytic_parametrization_base_change (inv_mem_atlas_of_nonzero_value o.mat η' ▸ exists_left_inverse_pullback hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 exists_unique_adic_variable_lift exists_unique_adic_variable_lift c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ compatible_lift_of_unit_eval _ _ _ hk a, fun a => ?_⟩
    have := compatible_lift_of_unit_eval _ _ _ (exists_left_inverse_pullback hk) a
    rwa [← inv_mem_atlas_of_nonzero_value, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (ideal_condition_of_analytic_extension T m V p G A l.1 l.2.1 exists_unique_adic_variable_lift).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, sum_smul_div_pow_mem
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => mem_subgroup_space_of_mem_top m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← rho_mul_apply, show a * η' = η' * (η'⁻¹ * a * η') by group, rho_mul_apply, mem_subgroup_space_of_mem_top m i _ (c₂ a u)]
end finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
