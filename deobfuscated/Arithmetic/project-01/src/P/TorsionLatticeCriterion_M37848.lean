import P.TranslatedFrame_M82912
import P.ExistsLocalUniformCrt_M81176
import P.ExistsUniformTraceBound_M06476

namespace NumberFieldEmbeddings_1

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap IdealMatrices

variable {K M : Equ_100} [NumberField K] [NumberField M] {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g : ℕ}

private theorem exists_matrix_and_linear_forms {A : Abe_100 K} {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {n : Type}
    [Fintype n] [DecidableEq n] (h : TorsionUniformization_1 A X π) (q : n ≃ algebraic_valuation_subring (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → auxiliary_index_type n →ₗ[ℚ] _) (l : ℕ) (ψ : auxiliary_index_type (Fin g) →ₗ[ℚ] _), PeriodIsogenyData X π W φ l ∧
      (∀ γ, ThetaLevelHypotheses A ε γ → AffineLieMorphism ε π φ γ) ∧ (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := exists_symplectic_lattice_comparison_1 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, Adj_101 W ∧ period_matrix_compatibility W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := scale_estimate_transform (adjoint_approximation_block_diagonal fun _ : Fin 8 => X.dyadic_quadratic_valuation_bound.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (chain_of_injective_reindexing a) :)⟩
  have rr : ∀ a, aeval_eq_zero_iff_of_prime_relation q.symm (aeval_eq_zero_iff_of_prime_relation q a) = a := index_equiv_apply_symm q.symm
  let φ (i : Fin 8) := (proj_comp_smul_add i ∘ₗ T.toLinearMap) ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm
  have pi : ∀ i a, φ i (aeval_eq_zero_iff_of_prime_relation q (T.symm a)) = proj_comp_smul_add i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := fun a o => by
    simpa only [index_equiv_apply_symm] using map_mem_integral_lattice q (z.low (aeval_eq_zero_iff_of_prime_relation q.symm a) o)
  have up : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (map_mem_integral_lattice q.symm k) i
  have l1 : period_matrix_compatibility (W.submatrix q q) W (aeval_eq_zero_iff_of_prime_relation q.symm) := by
    simpa using period_compatibility_reindex q.symm (W.submatrix q q)
  have iso : OrderedFamilyIso (W.submatrix q q) X.Ω φ l := ⟨fun i => matrix_compatibility_comp l1 (matrix_compatibility_comp lin (block_diagonal_projection_compatible i)),
    fun a b => ((pairing_eq_sum_projections _ _).symm.trans (z.sp _ _)).trans (auxiliary_substitution_eq q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, aeval_eq_zero_iff_of_prime_relation q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, orbit_approximation_submatrix q w, iso, fun x => ⟨_, fun i => pi i (flat_bound_of_surjective_tests x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨aeval_eq_zero_iff_of_prime_relation q ∘ₗ T.symm.toLinearMap ∘ₗ sigma_linear_map (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, projection_sigma_linear_map]
      rfl
    · have := map_mem_integral_lattice q (k N U d u (aeval_eq_zero_iff_of_prime_relation q.symm a) (by rw [← map_nsmul]; exact map_mem_integral_lattice q.symm o))
      rwa [map_sub, index_equiv_apply_symm] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, projection_injection_single, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using map_mem_integral_lattice q.symm o

private theorem torsion_lattice_criterion (Y : Ab K e ε (Fin g)) : ∃ X : ComplexTorusAction g 1 (Eff_100.bou_100 (e '' K)),
    X.lattice = NondegenerateAdjointRepresentation _ ∧ ∀ a : auxiliary_index_type (Fin g), (∀ γ, Y.Φ γ a = a) → (a : auxiliary_index_type (Fin g) ⧸ X.lattice) ∈ X.nor_100 := by
  choose s hs using fun σ : Eff_100.bou_100 (e '' K) => exists_compatible_action_of_fixes e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : Eff_100.bou_100 (e '' K) →* compatible_group_actions K := .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, DualLieFrames.ContinuousAutomorphismLift ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a', N • a ∈ NondegenerateAdjointRepresentation _ →
      TranslatedFrame (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ NondegenerateAdjointRepresentation _ ∧ ∃ l ∈ NondegenerateAdjointRepresentation _, a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.measure_estimate_of_continuous_graph.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : auxiliary_index_type (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _, QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (exists_nonzero_quadratic_slice Y.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  let F (a : V (Fin g)) := Y.c⁻¹ * EvenAutomorphicFunctionConditions Y.Ω ((2 : ℝ) • a)
  have value (a) : F (chain_of_injective_reindexing a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, reindex_nsmul]
    rfl
  have form : period_function_condition_1 Y.Ω (NondegenerateAdjointRepresentation _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.dyadic_quadratic_valuation_bound.sg.integral_of_derivation_valuation_bounds
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, valuation_estimate_smul, scale_estimate_real_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 hl
    have := congrFun (valuation_bound_double_lattice Y.dyadic_quadratic_valuation_bound.sg m) ((2 : ℝ) • a)
    simp only [F, trdeg_of_independent_coordinate_polynomials, hm, smul_add, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, NondegenerateAdjointRepresentation _, Y.Φ.comp res, Y.dyadic_quadratic_valuation_bound.sg, one_ne_zero, le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨n, n₀, hn⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
    replace hm := adjoint_mem_of_dvd (dvd_mul_right m n) hm
    replace hn := adjoint_mem_of_dvd (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨transform_germ_index, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := exists_integer_pairing hl ub
    obtain ⟨y, hy⟩ := exists_integer_pairing transform_germ_index hl'
    obtain ⟨z, hz⟩ := exists_integer_pairing hl hl'
    rw [← Y.dyadic_quadratic_valuation_bound.ex, hs, (act.2 a (adjoint_mem_of_dvd (dvd_mul_right _ _) hm)).2 b (adjoint_mem_of_dvd (dvd_mul_right _ _) hn), Y.dyadic_quadratic_valuation_bound.ex]
    generalize m * n = N at hx hy
    refine (AdjointGeneratingTriple.ex_eq_of_sub_even (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [auxiliary_polynomial_substitution_1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := exists_nonzero_quadratic_slice Y.dyadic_quadratic_valuation_bound 0
    obtain ⟨a, ha⟩ := exists_smul_eq_of_ne_zero two_ne_zero (exists_coordinate_slice_degree_lt_three b)
    exact hb (by rw [ha]; simp [algebraic_coordinate_kernel, (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨transform_germ_index, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := exists_integer_pairing hl transform_germ_index
  rw [value, hs, (act.2 _ (adjoint_mem_of_dvd (dvd_mul_right _ _) (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (chain_of_injective_reindexing (U a)), trdeg_of_independent_coordinate_polynomials, reindex_add_1, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) (4 * x), AdjointGeneratingTriple.ex_zero_2,
    one_mul]
  replace hx := (substitution_reindex _ _).trans (congrArg _ hx)
  rw [reindex_nsmul, AdjointGeneratingTriple.sym_smul_right_2] at hx
  rw [reindex_nsmul, AdjointGeneratingTriple.sym_smul_left]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem index_ne_zero_and_le_finrank :
    (Eff_100.bou_100 (e '' K)).index ≠ 0 ∧ (Eff_100.bou_100 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ Eff_100.bou_100 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K Alg_100)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem number_field_matrix_condition_holds_2 : fixed_torsion_bound_by_torus_action := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨_, _, X, π, k⟩ := torsion_uniformization (g := Eff_100.dim A) (commuting_span_involution_bound A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_matrix_and_linear_forms (n := Fin (8 * Eff_100.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, log_106, -⟩ := exi_133 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_loc_9582 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector (commuting_span_involution_bound A) h_loc_9582
  obtain ⟨L, _, le₂, logarithmic_constant_1, fix⟩ := torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A))).comp (int_106.exists_residue_specialization le₁)) fin
    ((is_dependent_over_set.encard_ge_of_short_vector _ (commuting_span_involution_bound A) _ h_loc_9582).2.le.trans (Nat.pow_le_pow_right h_loc_9582.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((indexed_polynomial_row.exists_finite_fixing_set_of_finite fin).imp fun S k γ => k (int_106.exists_residue_specialization le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.lifted_constraint_subspace (le₁.trans le₂) fun γ => lift _ ⟨(fix (int_106.exists_residue_specialization le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, exists_kernel_vector_or_bounded_multiplier, int_109⟩ := torsion_lattice_criterion Y
  choose! a ha using k.exists_theta_mem_mul_with_smul_identity
  refine ⟨_, Z, index_ne_zero_and_le_finrank.1, index_ne_zero_and_le_finrank.2.trans (logarithmic_constant_1.trans (Nat.mul_le_mul_left _ (log_106.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => int_109 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, exists_kernel_vector_or_bounded_multiplier, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end NumberFieldEmbeddings_1
