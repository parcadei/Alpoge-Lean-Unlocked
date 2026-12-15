import P.Szpiro_M14091
import P.LocalSqErrorCutoffEstimate_M29029
import P.NumField_InterField_M75167

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100

open CategoryTheory SmoothCurve_1 AlgebraicGeometry Polynomial IntermediateField EquivariantVectorCovectorFamily IsLocalRing KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def valuation_pair_condition (O : ValuationSubring F) (x y : K) (n : ℕ) : Prop := ∃ (δ : Derivation O (exists_seq_lift_with_algebraic_extension O x) (exists_seq_lift_with_algebraic_extension O x))
  (h : x ∈ exists_seq_lift_with_algebraic_extension O x), (δ ⟨x, h⟩ : K) = -(2 * y) ∧ relative_derivation_condition_1 δ ∧ mordell_derivation_hypothesis δ ∧ ∀ q : PrimeSpectrum (exists_seq_lift_with_algebraic_extension O x),
    (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
      ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

open valuation_extension_result in
theorem squarefree_unramified_lifting (blo_104 : witt_homogeneous_certificate.exists_derivation_intertwining_aeval) (hR : polynomial_representation_condition_1) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : quadratic_generator_presentation x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (H : n = 0 ∨ .X ∈ Ideal.span {a, a.derivative} ∧ a.coeff 0 ≠ 0 ∧ a.coeff 0 ∈ maximalIdeal O ^ n ∧ a.coeff 1 = 0) :
    valuation_pair_condition O x y n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := blo_104 O (exists_seq_lift_with_algebraic_extension O x) 1 (mem_valuation_subring_of_monic hrep hx hy hy2)
  have hs := filtration_eq_span (a := a) hrep hδ h2
  have mixed_anticommutator_eq_scaled_delta : element_of_quadratic_representation hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (generator_of_polynomial_representation hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, (generator_of_polynomial_representation hrep).2, congrArg Subtype.val (delta_eq_neg_twice (a := a) hrep hδ), ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · unfold mordell_derivation_hypothesis
    rw [hs]
    exact exists_local_derivation hrep hx hy hy2 hU
  obtain rfl | ⟨hX, a0, a1, a2⟩ := H
  · simp
  have le : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hq b)
  have bracket_quadratic_form_le : aeval (generator_of_polynomial_representation hrep) a ∈ q.asIdeal := quadratic_generator_sq hrep hy2 ▸ Ideal.pow_mem_of_mem _ (le mixed_anticommutator_eq_scaled_delta) 2 two_pos
  have definable_formula_exists_arrays : generator_of_polynomial_representation hrep ∈ q.asIdeal := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hX
    rw [← aeval_X (R := O) (generator_of_polynomial_representation hrep), ← e, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ bracket_quadratic_form_le) (Ideal.mul_mem_left _ _ (le y2))
  have eva_104 (p : O[X]) : aeval (generator_of_polynomial_representation hrep) p ∈ q.asIdeal ↔ p.coeff 0 ∈ q.asIdeal.comap (algebraMap O _) := by
    conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ definable_formula_exists_arrays)
  have definable_exists_finite_coefficient_data : q.asIdeal.comap (algebraMap O _) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun h => a0 (h.le ((eva_104 a).mp bracket_quadratic_form_le)))
  have hφ : (MvPolynomial.aeval 0 : MvPolynomial (Fin 2) O →ₐ[O] O ⧸ maximalIdeal O ^ n) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← aeval_algHom_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.zero_apply,
      Pi.zero_apply, ← coeff_zero_eq_aeval_zero', Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr a1]
    simp
  have h_loc_3617 : polynomial_bounds_mono hrep hx hy hy2 _ hφ (element_of_quadratic_representation hrep) = 0 := by rw [quadratic_representation_eq_aeval hrep, lift_aeval_eq, MvPolynomial.aeval_X]; rfl
  have h_mem_2215 : polynomial_bounds_mono hrep hx hy hy2 _ hφ (generator_of_polynomial_representation hrep) = 0 := by rw [generator_representation_eq_aeval hrep, lift_aeval_eq, MvPolynomial.aeval_X]; rfl
  generalize polynomial_bounds_mono hrep hx hy hy2 _ hφ = φ at h_loc_3617 h_mem_2215
  have h_loc_10952 (p : O[X]) : φ (aeval (generator_of_polynomial_representation hrep) p) = algebraMap O _ (p.coeff 0) := by
    rw [← aeval_algHom_apply, h_mem_2215, coeff_zero_eq_aeval_zero']
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (hs ▸ hc)
  obtain ⟨p, p', rfl⟩ := rep hrep s
  have p0 : IsUnit (p.coeff 0) := by
    by_contra h
    exact hsq (add_mem ((eva_104 p).mpr (definable_exists_finite_coefficient_data.ge h)) (Ideal.mul_mem_left _ _ (le mixed_anticommutator_eq_scaled_delta)))
  have := congrArg φ e
  simp only [map_add, map_mul, h_loc_3617, h_loc_10952, coeff_derivative, zero_add, a2, map_zero, mul_zero, zero_mul, add_zero,
    AlgHom.commutes] at this
  rw [← map_mul, eq_comm, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  exact (Ideal.unit_mul_mem_iff_mem _ p0).mp this

theorem transcendental_reciprocal_coprime (hB : SlopeComparisonHypotheses) (hS : intermediate_field_valuation_extension_condition_3) (hC : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) [PerfectField F] {x y : K} {a a' : O[X]} {n : ℕ}
    (hK : IsFunctionField_1 F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : FiniteNormalizationCriterion O x a)
    (h2 : FiniteNormalizationCriterion O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : valuation_pair_condition O x y n)
    (h4 : valuation_pair_condition O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurve_1 F, Nonempty (C.field ≃ₐ[F] K) ∧ (0 < n → valuation_threshold_condition C O (1 / n)) ∧ valuation_subring_index_condition_1 C O n := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.pole_bound_data O K x hx0
  obtain ⟨G', i, hi⟩ := hB.geometric_valuation_data_1 F K O x G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.scheme_data_3 F K x G' hK hx
  have hI := valuation_extension_condition_holds_11.finite_monomial_family_bound O K x G
  have h_loc_758 : IsProper G.t := (hB.valuation_geometry_data O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.fin, h2.fin])
  have h_loc_10644 : GeometricallyReduced G.t := valuation_extension_condition_holds_11.geometrically_reduced_of_reduced_base_change O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.red k, h2.red k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom O.subtype)) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have hM : integral_model_level_condition C O 1 G.t (e.hom ≫ i) := by
    refine ⟨h_loc_758, h_loc_10644, hpb, valuation_extension_condition_holds_11.exists_curve_derivation_bound F K O x a a' (polynomial_property_of_valuation hC) h1 h2 G, fun k _ s => ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    exact (valuation_extension_condition_holds_11.count_1 F K O x a a' hS h1 h2 hc G k).trans_le (H k)
  have := G.first_chart_condition
  have := G.second_chart_condition
  obtain ⟨δ, m, d, hD, hN, h3⟩ := h3
  obtain ⟨δ', m', d', hD', hN', -⟩ := h4
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have exists_continuous_polynomial_divided_difference : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  have hT (hn : 0 < n) : valuation_threshold_condition C O (1 / n) := by
    refine ⟨1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
      fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
    · rcases G.cover.ge (Set.mem_univ y) with hy | hy
      · obtain ⟨θ, hθ⟩ := invariant_family_cardinality_condition.valuation_chart_open_immersion hS hC ⟨δ, h0, hD, hN, h3⟩ G.t G.a G.reduced_period_matrix_estimate
        exact ⟨_, θ, hy, hθ⟩
      · obtain ⟨θ, hθ⟩ := invariant_family_cardinality_condition.valuation_chart_open_immersion hS hC (invariant_family_cardinality_condition.normalization_of_coprime_derivative h2 hc n) G.t G.b G.inr_desc_1
        exact ⟨_, θ, hy, hθ⟩
    · have h4 : (T.card : ℝ) ≤ 1 := by
        have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
          le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      dsimp only
      rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) h4
  obtain ⟨θ, ι, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := local_sq_error_cutoff_estimate hC G.t G.a δ G.reduced_period_matrix_estimate h0 hD hN
  obtain ⟨θ', ι', h_loc_7735, -, h_loc_17425, h_le_44, -⟩ := local_sq_error_cutoff_estimate hC G.t G.b δ' G.inr_desc_1
    (fun h => d0 (Subtype.ext (by simp [← exists_continuous_polynomial_divided_difference, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (curve_point_vanishing_of_fiber_hypotheses.trans h_loc_17425.symm))
  have psi_middle_block := G.meet.lift_fst _ _ (curve_point_vanishing_of_fiber_hypotheses.trans h_loc_17425.symm)
  have psi_right_coordinate := G.meet.lift_snd _ _ (curve_point_vanishing_of_fiber_hypotheses.trans h_loc_17425.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at psi_middle_block psi_right_coordinate
  replace psi_middle_block : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) psi_middle_block).symm
  replace psi_right_coordinate : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) psi_right_coordinate).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [psi_middle_block, psi_right_coordinate, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [psi_middle_block, psi_middle_block, psi_right_coordinate, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext exists_continuous_polynomial_divided_difference)
  have spe_100 : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (integer_ring_criterion_of_saturation _).2, (h_le_44 _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  obtain ⟨δ₀, pair_eq_code_of_equality, specialize_bivariate_coeffs_2, -, coordinate_bound_of_growth⟩ := h1.aev_100
  obtain ⟨E⟩ := coordinate_bound_of_growth (ResidueField O)
  obtain ⟨φ, hφ⟩ := E.symm ⟨0, by rw [← coeff_zero_eq_aeval_zero']; exact (residue_eq_zero_iff _).2 a0, by
    rw [← coeff_zero_eq_aeval_zero', coeff_derivative, zero_add, a1, zero_mul, map_zero]⟩
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (exists_seq_lift_with_algebraic_extension O x), q = .comap φ.toRingHom (closedPoint _) := ⟨_, rfl⟩
  have bracket_quadratic_form_le : (spec φ.toRingHom ≫ G.a) (closedPoint _) = G.a q := by rw [hq]; rfl
  have definable_formula_exists_arrays : ¬(G.t.stalkMap (G.a q)).hom.FormallySmooth := by
    rw [valuation_extension_condition_holds_11.stalk_map_on_prime_spectrum G.t G.a G.reduced_period_matrix_estimate q, hS _ _ δ₀ specialize_bivariate_coeffs_2 pair_eq_code_of_equality q.asIdeal]
    rintro ⟨b, hb⟩
    refine hb ?_
    rw [hq]
    exact Ideal.mem_comap.2 ((hφ b).symm ▸ zero_mem _ : φ (δ₀ b) ∈ _)
  have eva_104 : G.a q ∈ G.a.opensRange := ⟨q, rfl⟩
  refine ⟨C, ⟨eK⟩, hT, 1, G.X, hI, G.t, _, fun z => if z = G.a q then n else 1,
    fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, θ,
    fun z => if z ∈ G.a.opensRange then 1 else -ι ⟨x, m⟩ ^ 2, hM, fun z => ?_, ResidueField O, _,
    spec (algebraMap O _), 1, 1, fun _ => spec φ.toRingHom ≫ G.a, fun _ => 1, fun _ _ => 1,
    fun _ => ⟨?_, bracket_quadratic_form_le ▸ definable_formula_exists_arrays⟩, fun _ z => ?_, fun _ _ => ?_, linearIndependent_unique_iff.2 one_ne_zero, ?_⟩
  · dsimp only
    by_cases hz : z ∈ G.a.opensRange
    · rw [if_pos hz, if_pos hz, one_smul]
      refine ⟨hz, c1, ?_⟩
      split_ifs with h
      · rw [valuation_extension_condition_holds_11.stalk_map_on_prime_spectrum G.t G.a G.reduced_period_matrix_estimate q, hS _ _ δ hD h0 q.asIdeal] at definable_formula_exists_arrays
        refine .inr fun c hc => ?_
        obtain ⟨s, hs, h5⟩ := curve_point_bound_of_auxiliary_bounds q c (h ▸ hc)
        exact h3 q (by simpa using definable_formula_exists_arrays) s hs c h5
      · exact .inl rfl
    · rw [if_neg hz, if_neg hz, if_neg fun h : z = G.a q => hz (h ▸ eva_104), ← spe_100]
      exact ⟨(G.cover.ge (Set.mem_univ z)).resolve_left hz, h_loc_7735, .inl rfl⟩
  · rw [Category.assoc, G.reduced_period_matrix_estimate, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · dsimp only
    split_ifs
    · simpa using (integer_ring_criterion_of_saturation 1).1
    · convert (h_le_44 (⟨x⁻¹, m'⟩ ^ 4)).1 using 1
      rw [map_pow, eq_inv_of_mul_eq_one_left e1]
      ring
  · dsimp only
    rw [bracket_quadratic_form_le, if_pos eva_104, one_pow, div_one]
    exact ⟨1, map_one _, map_one _⟩
  · simp only [bracket_quadratic_form_le, if_true, Finset.univ_unique, Finset.sum_singleton, le_refl]

open EquivariantVectorCovectorFamily.valuation_support_condition_holds (rational_valuation_subring is_unit_two_of_odd_char five_not_is_unit squarefree_of_map_of_unit_coeff) in
theorem height_one_of_witt_certificate (pl : valued_extension_condition.AbsoluteValueExtensionLaws) (hb : SlopeComparisonHypotheses) (hj : witt_homogeneous_certificate.exists_derivation_intertwining_aeval) (hr : witt_homogeneous_certificate.polynomial_map_family_condition)
    (hc : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) (hs : witt_homogeneous_certificate.number_field_height_condition) : exists_curve_over_rat_with_index_condition := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := number_field_abs_condition_holds_2 hb (invariant_family_cardinality_condition.A.map rational_valuation_subring.subtype)
    invariant_family_cardinality_condition.mapped_polynomial_a_separable.squarefree (by rw [invariant_family_cardinality_condition.polynomial_a_monic.natDegree_map, invariant_family_cardinality_condition.auxiliary_degree_eq_eight])
  have : CharZero K := algebraRat.charZero K
  have eventually_distance_bound_of_rationality : IsCoprime invariant_family_cardinality_condition.A.reverse invariant_family_cardinality_condition.A.reverse.derivative := invariant_family_cardinality_condition.reverse_a_eq_b ▸ invariant_family_cardinality_condition.polynomial_b_coprime_derivative
  have h_loc_9025 : IsUnit (invariant_family_cardinality_condition.A.coeff 8) := invariant_family_cardinality_condition.coeff_octic_eight ▸ isUnit_one
  have sq := squarefree_of_map_of_unit_coeff _ 8 h_loc_9025 invariant_family_cardinality_condition.mapped_polynomial_a_separable.squarefree
  have a1 : invariant_family_cardinality_condition.A.coeff 0 ∈ maximalIdeal rational_valuation_subring ^ 2 := by
    rw [invariant_family_cardinality_condition.constant_coeff_eq, show (25 : rational_valuation_subring) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow five_not_is_unit 2
  have a0 : invariant_family_cardinality_condition.A.coeff 0 ≠ 0 := fun h => by
    have := congrArg rational_valuation_subring.subtype (invariant_family_cardinality_condition.constant_coeff_eq ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  rw [reverse_map_of_injective (f := rational_valuation_subring.subtype) Subtype.val_injective invariant_family_cardinality_condition.A] at hdr
  obtain ⟨C, ⟨e⟩, -, hT⟩ := wit_100.transcendental_reciprocal_coprime hb (geometric_valuation_extension hr hc hs) hc hK hd.1
    (mul_ne_zero two_ne_zero fun h : y = 0 => hd.2.2.2 (h ▸ zero_mem _))
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x y invariant_family_cardinality_condition.A is_unit_two_of_odd_char hd sq ⟨8, h_loc_9025⟩ invariant_family_cardinality_condition.aeval_unramified_of_derivations_eq_zero)
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x⁻¹ (y / x ^ 4) invariant_family_cardinality_condition.A.reverse is_unit_two_of_odd_char hdr (Separable.squarefree eventually_distance_bound_of_rationality)
      ⟨0, by rw [invariant_family_cardinality_condition.reverse_a_eq_b, invariant_family_cardinality_condition.constant_coeff_eq_one_1]; exact isUnit_one⟩ (formally_unramified_derivative_quotient _ eventually_distance_bound_of_rationality)) eventually_distance_bound_of_rationality
    (wit_100.squarefree_unramified_lifting hj valued_subfield_property_2 is_unit_two_of_odd_char hd sq invariant_family_cardinality_condition.aeval_unramified_of_derivations_eq_zero (.inr ⟨invariant_family_cardinality_condition.variable_mem_neg_weight, a0, a1, invariant_family_cardinality_condition.coeff_octic_one⟩))
    (wit_100.squarefree_unramified_lifting hj valued_subfield_property_2 is_unit_two_of_odd_char hdr (Separable.squarefree eventually_distance_bound_of_rationality) (formally_unramified_derivative_quotient _ eventually_distance_bound_of_rationality) (.inl rfl))
    (Ideal.pow_le_self two_ne_zero a1) invariant_family_cardinality_condition.coeff_octic_one fun k _ _ => Set.encard_le_one_iff.mpr fun c d h h' =>
      (invariant_family_cardinality_condition.integral_family_over_fraction_field k c h.1 h.2).trans (invariant_family_cardinality_condition.integral_family_over_fraction_field k d h'.1 h'.2).symm
  obtain ⟨l, -, hl⟩ := CoprimeTripleSequence.exists_auxiliary_scale pl
  exact ⟨C, l.maximalIdeal, three_le_minpoly_criterion hb C K e hK _ hli hreg, hl ▸ hT⟩

end w_arith.ValuedFieldExtensions_5.wit_100
