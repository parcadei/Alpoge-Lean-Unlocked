import P.QuarterShiftDecomposition_M29979
import P.MemPeriodLatticeIff_M92043
import P.EquivariantPeriodAction_M79231
import P.FrobeniusLiftBound_M01129

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K int_106 PairedCoreHypotheses DualLieFrames.T is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Filter Topology

variable {g m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {σ : RingAut ℂ}

theorem scaled_root_parameter_relation (s : Adj_101 Ω) {a a'} {d : ℂ} (h : ∀ b, σ (exi_110 m Ω a b) = d * exi_110 m Ω a' b) :
    conjugate_coordinate_relation (weierstrass_root_parameters m Ω) σ (eve_101 Ω a) (eve_101 Ω a') := by
  simp only [s.four_tuple_congr, Pi.smul_apply, smul_eq_mul, map_mul] at h
  exact ⟨_, funext fun b => ((eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (AdjointGeneratingTriple.ex_pow_succ_ne_zero _))).2 (h b)).trans (by
    rw [← mul_assoc d, ← mul_assoc]
    rfl)⟩

theorem conjugate_relation_smul {k : ℕ} (k₀ : k ≠ 0) {z w} (h : conjugate_coordinate_relation (weierstrass_root_parameters (4 * k) Ω) σ z w) :
    conjugate_coordinate_relation (weierstrass_root_parameters 4 Ω) σ (k • z) (k • w) := by
  have lt (a : Fin 4) : k * a < 4 * k := by nlinarith [a.2, k₀.bot_lt]
  have sub (b : FiniteRelationWitnesses (Fin g) 4) : ∃ b', ∀ z, weierstrass_root_parameters 4 Ω (k • z) b = weierstrass_root_parameters (4 * k) Ω z b' := by
    refine ⟨(fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩), fun z => ?_⟩
    rw [weierstrass_root_parameters, weierstrass_root_parameters, show field_range_le_of_ratios_generate (m := 4 * k) _ = field_range_le_of_ratios_generate b by ext <;> simp only [field_range_le_of_ratios_generate] <;> push_cast <;> field_simp,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.cast_mul, mul_assoc]
  refine h.imp fun c hc => funext fun b => ?_
  obtain ⟨b', e⟩ := sub b
  rw [Pi.smul_apply, e, e]
  exact congrFun hc b'

theorem theta_character_torsion_relation {E : ℚ → Alg_100} {θ : auxiliary_index_type (Fin g) → Alg_100} (h : EvenThetaCharacter 2 E θ) {U : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)} (m₀ : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → U a - a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) {a b} (ha : m • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) (hb : m • b ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) :
    E (auxiliary_polynomial_substitution_1 (U a) (U b)) = E (auxiliary_polynomial_substitution_1 a b) := by
  have key {a} (ha : m • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g)) : ∃ y ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, U a = a + (2 * m) • y := by
    obtain ⟨b, rfl⟩ := exists_smul_eq_of_ne_zero (m := 2 * m) (by positivity) a
    exact ⟨_, hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha),
      by rw [smul_sub, add_sub_cancel, map_nsmul]⟩
  obtain ⟨x, hx, p⟩ := key ha
  obtain ⟨y, hy, q⟩ := key hb
  obtain ⟨r, -, e₁, -⟩ := IntegralPolynomials_4.adjoint_pairings_integral ha hy
  obtain ⟨s, -, e₂, -⟩ := IntegralPolynomials_4.adjoint_pairings_integral hx hb
  obtain ⟨t, -, e₃, -⟩ := IntegralPolynomials_4.adjoint_pairings_integral hx hy
  rw [p, q, ← mul_one (E (auxiliary_polynomial_substitution_1 a b)), ← even_theta_character_even h (r + s + 2 * m ^ 2 * t), ← h.add]
  congr 1
  simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_add, map_nsmul, LinearMap.smul_apply, LinearMap.add_apply] at e₁ e₂ e₃ ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ ⊢
  push_cast
  linear_combination 2 * e₁ + 2 * e₂ + 4 * m ^ 2 * e₃

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {j : V (Fin g) →+ BoundedCoefficientFamily A e} {hσ : ∀ z ∈ K, σ (e z) = e z}

open CategoryTheory in
theorem exists_torsion_preimage (t : PeriodUniformization A Ω j) {n : ℕ} {a'} (h : j (n • a') = 0) : ∃ a, j (n • a) = 0 ∧ exists_alg_equiv_of_fixed_values A hσ (j a) = j a' := by
  obtain ⟨a, ha⟩ := t.exists_theta_mem_mul_with_smul_identity (exists_alg_equiv_of_fixed_values A (σ := σ.symm) (fun z m => σ.symm_apply_eq.2 (hσ z m).symm) (j a'))
  refine ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, h, map_zero], ?_⟩
  rw [ha]
  refine PairedCoreHypotheses.WittCoordinateLift.ext ?_
  change PairedCoreHypotheses.specMap_1 (σ : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 (σ.symm : ℂ →+* ℂ) ≫ (j a').derivation_compatibility_of_realizations = _
  rw [← Category.assoc, ← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp]
  simp

theorem theta_galois_coordinate_relation (t : PeriodUniformization A Ω j) (h : ∀ (n : ℕ) a a', n ≠ 0 → j (n • a) = 0 → exists_alg_equiv_of_fixed_values A hσ (j a) = j a' →
    conjugate_coordinate_relation (weierstrass_root_parameters 4 Ω) σ (eve_101 Ω a) (eve_101 Ω a')) {a a'} (p : exists_alg_equiv_of_fixed_values A hσ (j a) = j a') :
    conjugate_coordinate_relation (weierstrass_root_parameters 4 Ω) σ (eve_101 Ω a) (eve_101 Ω a') := by
  have s := t.sg
  obtain ⟨Λ, -, integer_matrix_certificate_spec⟩ := projective_lattice_embedding_weierstrass s
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  obtain ⟨q, hq⟩ := t.height_bound_of_local_estimates hσ (P a')
  have key : ∀ i l, q (P a') i * weierstrass_root_parameters 4 Ω (P a') l = q (P a') l * weierstrass_root_parameters 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (integer_matrix_certificate_spec.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (dense_rat a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨⟨n, v, n₀, r⟩, _, w⟩ => ?_)
    obtain ⟨k, k₀, hk⟩ := t.ker.2
    obtain ⟨b₀, z, y⟩ := exists_torsion_preimage (hσ := hσ) t (n := k * n) (a' := b) (by
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, r, hk _ (mem_lattice_iff_exists_embedding.2 ⟨v, rfl⟩)])
    obtain ⟨d, hd⟩ := w _ _ y (by rw [hP])
    obtain ⟨c, hc⟩ := h _ _ _ (mul_ne_zero k₀ n₀) z y
    have d0 : d ≠ 0 := fun z => (addition_law_map (bihomogeneous_addition_of_orbit_approximation s) σ).ne b₀ (by rw [hd, z, zero_smul])
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun hc i
    simp only [s.four_tuple_congr, map_mul, e2, Pi.smul_apply, smul_eq_mul] at e1
    refine mul_left_cancel₀ d0 ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← e1, ← e1, hP]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (s.reduction_ne_zero_of_even (m := 4) (by decide) four_ne_zero a')
  refine scaled_root_parameter_relation s (d := d * q (P a') l / exi_110 4 Ω a' l) fun i => ?_
  rw [congrFun hd i, div_mul_eq_mul_div, eq_div_iff hl, s.four_tuple_congr, ← hP]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_left_comm (q _ i), key, mul_left_comm _ (q _ l), ← mul_assoc]

theorem torsion_action_of_fixed_points [NumberField K] (t : PeriodUniformization A Ω j) (principal : ∀ l, j (exists_kernel_vector_or_bounded_multiplier l) = 0) {M : ℕ} (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M)
    (root : σ (ex (1 / 8)) = ex (1 / 8)) (fixed : ∀ P, (4 * M ^ 2) • P = 0 → exists_alg_equiv_of_fixed_values A hσ P = P) :
    (∀ b : FiniteRelationWitnesses (Fin g) M, σ (complex_relation_coefficient b) = complex_relation_coefficient b) ∧
      ∀ a a', exists_alg_equiv_of_fixed_values A hσ (j a) = j a' → conjugate_coordinate_relation (weierstrass_root_parameters M Ω) σ (eve_101 Ω a) (eve_101 Ω a') := by
  have s := t.sg
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨_, _, X, π, definable_vector_combination, rfl, hπ⟩ := exists_torsion_uniformization_of_periods t hε
  obtain ⟨γ, hγ⟩ := exists_compatible_action_of_fixes e hσ
  have inj := PairedCoreHypotheses.point_map_injective A (i := algebraMap K Alg_100) e rfl
  have ker (a) : j a = 0 ↔ a ∈ BranchedFiberData g := ⟨fun h => t.ker.1 h, fun h => (mem_lattice_iff_exists_embedding.1 h).elim fun l q => q ▸ principal l⟩
  have act (Q : PairedCoreHypotheses.TranslatedThresholdFamily A) : exists_alg_equiv_of_fixed_values A hσ (PairedCoreHypotheses.WittCoordinateLift.map A e rfl Q) = PairedCoreHypotheses.WittCoordinateLift.map A e rfl (γ • Q) :=
    (ThetaLevelHypotheses.ring_hom_comp_compatible rfl _ _ (embedding_comp_fixed hσ) Q).trans (ThetaLevelHypotheses.ring_hom_comp_compatible (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * M ^ 2) (Q : PairedCoreHypotheses.TranslatedThresholdFamily A) (h : n • Q = 0) : γ • Q = Q := inj ((act Q).symm.trans
    (fixed _ (d.elim fun c q => by rw [← map_nsmul, q, mul_nsmul, h, nsmul_zero, map_zero])))
  have zero (a) (h : a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) : π (1 • a) = 0 := inj (by rw [one_smul, hπ, map_zero, ker, mem_branched_fiber_iff_1]; exact h)
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, law⟩ := (definable_vector_combination.bounded_doubled_coordinates one_ne_zero zero).exists_computable_theta_level
  replace law := law γ (definable_vector_combination.affine_lie_morphism_of_torsion_fixed one_ne_zero zero (e.injective (by rw [← hγ, hε]; simpa using root))
    (fix ((h_loc_9582.trans (dvd_pow_self M two_ne_zero)).mul_left 4)))
  have affine_map_intertwines := X.measure_estimate_of_continuous_graph.affine_map_intertwines 2 le_rfl
  have up {m n : ℕ} {a : auxiliary_index_type (Fin g)} (d : m ∣ n) (h : m • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) : n • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one {N : ℕ} {U : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)} (u : ∀ a, (4 * M ^ 2 * N) • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → Unit →
      γ • π a = π (U a)) (a) (h : (4 * M ^ 2) • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) : U a - a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := definable_vector_combination.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← u a (up (dvd_mul_right _ _) h) (),
      fix dvd_rfl _ (by rw [← map_nsmul, ← zero _ h, one_smul]), sub_self])
  have c₀ : c ≠ 0 := (exists_nonzero_quadratic_slice dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have mem (a) : eve_101 X.Ω a ∈ period_subgroup_locus X.Ω ↔ j a = 0 := by
    rw [ker, mem_lattice_iff_exists_embedding]
    exact ⟨fun ⟨l, q⟩ => ⟨_, P.injective (by rw [hP, ← q]; exact (period_map_eq_mul_vec _ l).symm)⟩,
      fun ⟨l, q⟩ => ⟨Sum.elim l.1 l.2, q ▸ (period_map_eq_mul_vec _ _).symm⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {a} (h : j (n • a) = 0) : ∃ b, chain_of_injective_reindexing b = a := IntegralPolynomials_4.exists_preimage_of_is_rat
    ((mem_lattice_iff_exists_embedding.1 ((ker _).1 h)).elim fun l q => ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n a).trans q⟩)
  have val (m a b) : exi_110 m X.Ω (chain_of_injective_reindexing a) b = c * e (exists_homogeneous_polynomial_over_algebra m ε θ a b) := by
    rw [← SchemeDifferentials.reindex_reduction_eq, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, map_mul, dyadic_quadratic_valuation_bound.ex, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm]
  have tor {m : ℕ} (h : Even m) (m₀ : m ≠ 0) : Gal_100 e (period_subgroup_locus X.Ω) (weierstrass_root_parameters m X.Ω) :=
    have k := exists_projective_torus_embedding s h m₀
    ⟨k.1, k.2, k.4, k.3, k.5, fun z n n₀ q => by
      obtain ⟨a, rfl⟩ := P.surjective z
      rw [← map_nsmul, hP, mem] at q
      obtain ⟨a, rfl⟩ := rat n₀ q
      exact ⟨_ * c, exists_homogeneous_polynomial_over_algebra m ε θ a, hP ▸ ((eq_inv_smul_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)).2 (s.four_tuple_congr m (chain_of_injective_reindexing a)).symm).trans
        (funext fun b => by rw [Pi.smul_apply, val]; exact (mul_assoc _ _ _).symm)⟩⟩
  have fin {m : ℕ} (h : Even m) (d : m ∣ M) (n : ℕ) (a a') (n₀ : n ≠ 0) (q : j (n • a) = 0)
      (p : exists_alg_equiv_of_fixed_values A hσ (j a) = j a') : conjugate_coordinate_relation (weierstrass_root_parameters m X.Ω) σ (eve_101 X.Ω a) (eve_101 X.Ω a') := by
    have m₀ := ne_zero_of_dvd_ne_zero M₀ d
    obtain ⟨a, rfl⟩ := rat n₀ q
    replace q := up (dvd_mul_left n (4 * M ^ 2)) (mem_branched_fiber_iff.1 ((ker _).1 q))
    obtain ⟨U, ⟨-, u₁⟩, finite_index_system_data⟩ := law (4 * M ^ 2 * n) (by positivity)
    refine (con_102 (tor h m₀) (scaled_root_parameter_relation s (a' := chain_of_injective_reindexing (U a)) (d := σ c / c) fun b => ?_)).2 (by
      rw [← hP, ← map_sub, hP, mem, map_sub, ← p, ← hπ, ← hπ, act]
      exact sub_eq_zero.2 (congrArg _ (finite_index_system_data a q ()).symm))
    obtain ⟨y, y₁, y₂, y₃⟩ := exists_adjoint_correction affine_map_intertwines m₀ (fun x k => one finite_index_system_data x
      (up (mul_dvd_mul (by decide) (pow_dvd_pow_of_dvd d 2)) k)) (PolynomialSystems.smul_coordinate_mem m₀ b)
    have rational_matrix_bound_of_similitude := up ((d.trans (dvd_pow_self M two_ne_zero)).mul_left 4 |>.mul_right n) (PolynomialSystems.smul_coordinate_mem m₀ b)
    have skew_adjoint_of_hermitian_contraction : (4 * M ^ 2 * n) • m • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := by rw [smul_comm]; exact nsmul_mem q m
    have valuation_bound_polynomial_eval := (automorphic_norm_of_orbit_approximation s one_ne_zero).eve_101 (m • U a + exists_coordinate_slice_degree_lt_three b) y y₁
    beta_reduce at valuation_bound_polynomial_eval
    rw [dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at valuation_bound_polynomial_eval
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, exists_homogeneous_polynomial_over_algebra, exists_homogeneous_polynomial_over_algebra, map_mul γ.1,
      (u₁ _ rational_matrix_bound_of_similitude).2 _ skew_adjoint_of_hermitian_contraction, (u₁ _ (by rw [smul_add]; exact add_mem skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude)).1, map_add, map_nsmul, y₂, ← add_assoc, valuation_bound_polynomial_eval,
      ← mul_assoc, ← affine_map_intertwines.add, ← mul_one (ε (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) _)), ← y₃, ← affine_map_intertwines.add]
    congr 4
    simp only [auxiliary_polynomial_substitution_1, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (m • U a).1,
      dotProduct_comm (m • U a).2]
    ring
  have ev : Even M := even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)
  refine ⟨fun b => ?_, fun a a' p => ?_⟩
  · have := NeZero.mk M₀
    obtain ⟨U, ⟨-, u₁⟩, finite_index_system_data⟩ := law (4 * M ^ 2 * 1) (by positivity)
    have d : M ∣ 4 * M ^ 2 * 1 := ⟨4 * M, by ring⟩
    rw [show complex_relation_coefficient b = e (ε (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three (b.1, 0)) (exists_coordinate_slice_degree_lt_three (0, b.2)))) by
      simp [hε, complex_relation_coefficient, auxiliary_polynomial_substitution_1, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate, complex_of_rooted_direction_system, dotProduct], hγ, (u₁ _ (up d (PolynomialSystems.smul_coordinate_mem M₀ _))).2 _
      (up d (PolynomialSystems.smul_coordinate_mem M₀ _)), theta_character_torsion_relation affine_map_intertwines M₀ (fun x k => one finite_index_system_data x (up ⟨2, by ring⟩ k)) (PolynomialSystems.smul_coordinate_mem M₀ _)
      (PolynomialSystems.smul_coordinate_mem M₀ _)]
  obtain ⟨φ, hφ⟩ : ∃ φ, quotient_action_compatible (Λ := period_subgroup_locus X.Ω) (weierstrass_root_parameters M X.Ω) σ φ := by
    refine MatrixParameterBounds.galois_orbit_conjugate_coordinates (tor ev M₀) hγ (fun z n n₀ q => ?_) fun w w' n n₀ q q' => ?_
    · obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', ha⟩ := t.exists_theta_mem_mul_with_smul_identity (exists_alg_equiv_of_fixed_values A hσ (j a))
      rw [← map_nsmul, hP, mem] at q
      exact ⟨_, hP ▸ fin ev dvd_rfl n _ _ n₀ q ha.symm⟩
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    rw [← map_nsmul, hP, mem] at q q'
    obtain ⟨a, ha, ha'⟩ := exists_torsion_preimage (hσ := hσ) t q
    obtain ⟨b, hb, hb'⟩ := exists_torsion_preimage (hσ := hσ) t q'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨fin ev dvd_rfl n _ _ n₀ ha ha', fin ev dvd_rfl n _ _ n₀ hb hb', fin ev dvd_rfl n _ _ n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩
  have four := theta_galois_coordinate_relation t (fin (by decide) (.trans (by decide) h_loc_9582)) p
  obtain ⟨k, rfl⟩ := (show 4 ∣ 8 by decide).trans h_loc_9582
  have k₀ := right_ne_zero_of_mul M₀
  obtain ⟨z, hz⟩ : ∃ z, k • z = eve_101 X.Ω a :=
    ⟨(k : ℂ)⁻¹ • _, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀)]⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (φ z)
  rw [← hz] at four ⊢
  refine hφ _ _ ?_
  rw [QuotientAddGroup.mk_nsmul, map_nsmul, ← hw, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
  exact (con_102 (tor (by decide) four_ne_zero) (conjugate_relation_smul k₀ (hφ _ _ hw.symm))).1 four

end NumberFieldEmbeddings_1
