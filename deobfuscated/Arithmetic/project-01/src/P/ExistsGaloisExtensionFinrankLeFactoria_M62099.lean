import P.TorsionActionOfFixedPoints_M99828

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K int_106 PairedCoreHypotheses DualLieFrames.T is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module

open Polynomial IntermediateField in
private theorem exists_galois_extension_finrank_le_factorial (F : Equ_100) [NumberField F] :
    ∃ (L : Equ_100) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧ finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ Alg_100)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet Alg_100)) (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ Alg_100)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet Alg_100), {}, .of_separable_splitting_field sep, ?_, ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2 (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective _ Alg_100)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g k N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ BoundedCoefficientFamily A e}

theorem exists_galois_extension_finrank_le (t : PeriodUniformization A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l, j (k • exists_kernel_vector_or_bounded_multiplier l) = 0) (N₀ : N ≠ 0) (h_loc_9582 : 8 ∣ N) :
    ∃ (L : Equ_100) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a', IsRat a →
        exists_alg_equiv_of_fixed_values A hσ (j a) = j a' → ∃ t : ℂ, σ ∘ exi_109 N Ω ((N : ℝ) • a) = t • exi_109 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨_, _, X, π, definable_vector_combination, rfl, hπ⟩ := exists_torsion_uniformization_of_periods t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector A T₀
  obtain ⟨L₁, _, le₁, log_106, h_loc_20612⟩ := IdealMatrices.torsion_action_of_finite_stabilizer
    (DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily A)) fin (is_dependent_over_set.encard_ge_of_short_vector _ A _ T₀).2.le (indexed_polynomial_row.exists_finite_fixing_set_of_finite fin)
  obtain ⟨L₂, _, le₂, root, logarithmic_constant_1, -⟩ := IdealMatrices.exi_133 (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← ex_int_mul,
      AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) 1 (by push_cast; ring), AdjointGeneratingTriple.ex_zero_2]))
  obtain ⟨L, _, _, h_loc_13081, h_arg_14606⟩ := exists_galois_extension_finrank_le_factorial L₂
  rw [t.dim] at log_106
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans h_loc_13081), h_arg_14606.trans (Nat.factorial_le
    (logarithmic_constant_1.trans (Nat.mul_le_mul_right _ log_106))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_compatible_action_of_fixes e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (h_loc_13081 m)))
  have inj := PairedCoreHypotheses.point_map_injective A (i := algebraMap K Alg_100) e rfl
  have act (Q : PairedCoreHypotheses.TranslatedThresholdFamily A) : exists_alg_equiv_of_fixed_values A hσ (PairedCoreHypotheses.WittCoordinateLift.map A e rfl Q) = PairedCoreHypotheses.WittCoordinateLift.map A e rfl (γ • Q) :=
    (ThetaLevelHypotheses.ring_hom_comp_compatible rfl _ _ (embedding_comp_fixed hσ) Q).trans (ThetaLevelHypotheses.ring_hom_comp_compatible (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : PairedCoreHypotheses.TranslatedThresholdFamily A) (h : n • Q = 0) : γ • Q = Q :=
    (h_loc_20612 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) : π (k • a) = 0 := inj ((mem_lattice_iff_exists_embedding.1 (mem_branched_fiber_iff_1.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, law⟩ := (definable_vector_combination.bounded_doubled_coordinates k₀ zero).exists_computable_theta_level
  obtain ⟨a, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat r
  obtain ⟨n, n₀, q⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
  obtain ⟨U, ⟨-, u₁⟩, finite_index_system_data⟩ := law γ (definable_vector_combination.affine_lie_morphism_of_torsion_fixed k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((h_loc_9582.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace finite_index_system_data : ∀ a, (4 * N ^ 2 * n) • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → γ • π a = π (U a) := fun a h => finite_index_system_data a h ()
  have affine_map_intertwines := X.measure_estimate_of_continuous_graph.affine_map_intertwines 2 le_rfl
  have up {m n : ℕ} {a : auxiliary_index_type (Fin g)} (d : m ∣ n) (h : m • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) : n • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) : U a - a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := definable_vector_combination.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← finite_index_system_data a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (exists_nonzero_quadratic_slice dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) : exi_110 m X.Ω (chain_of_injective_reindexing a) b = c * e (exists_homogeneous_polynomial_over_algebra m ε θ a b) := by
    rw [← SchemeDifferentials.reindex_reduction_eq, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, map_mul, dyadic_quadratic_valuation_bound.ex, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) : σ (exi_110 N X.Ω (chain_of_injective_reindexing a) b) = σ c / c * exi_110 N X.Ω (chain_of_injective_reindexing (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ := exists_adjoint_correction affine_map_intertwines N₀ (fun x h => one x (up ⟨2, by ring⟩ h)) (PolynomialSystems.smul_coordinate_mem N₀ b)
    have rational_matrix_bound_of_similitude := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (PolynomialSystems.smul_coordinate_mem N₀ b)
    have skew_adjoint_of_hermitian_contraction : (4 * N ^ 2 * n) • N • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := by rw [smul_comm]; exact nsmul_mem q N
    have valuation_bound_polynomial_eval := (automorphic_norm_of_orbit_approximation s one_ne_zero).eve_101 (N • U a + exists_coordinate_slice_degree_lt_three b) y y₁
    beta_reduce at valuation_bound_polynomial_eval
    rw [dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at valuation_bound_polynomial_eval
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, exists_homogeneous_polynomial_over_algebra, exists_homogeneous_polynomial_over_algebra, map_mul γ.1,
      (u₁ _ rational_matrix_bound_of_similitude).2 _ skew_adjoint_of_hermitian_contraction, (u₁ _ (by rw [smul_add]; exact add_mem skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude)).1, map_add, map_nsmul, y₂, ← add_assoc, valuation_bound_polynomial_eval,
      ← mul_assoc, ← affine_map_intertwines.add, ← mul_one (ε (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) _)), ← y₃, ← affine_map_intertwines.add]
    congr 4
    simp only [auxiliary_polynomial_substitution_1, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_embedding.1 (t.ker.1 (show j (chain_of_injective_reindexing (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, finite_index_system_data a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.even_theta_lattice_translate (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582))] at key
  refine ⟨σ c / c * ex (N ^ 2 * sym a' (exists_kernel_vector_or_bounded_multiplier l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, generic_point_eq_orbit_eval s, generic_point_eq_orbit_eval s, smul_eq_mul, mul_assoc]
  exact key b

end NumberFieldEmbeddings_1
