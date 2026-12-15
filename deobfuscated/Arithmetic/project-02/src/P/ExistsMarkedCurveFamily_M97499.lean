import P.CurveValuationCondition_M52777
import P.ExistsBalancedAffineRescaling_M49752
import P.HeightOneOfGrowthBounds_M26991

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.UniformTestBounds

open CategoryTheory SmoothCurve_1 AlgebraicGeometry Polynomial IntermediateField EquivariantVectorCovectorFamily IsLocalRing KaehlerDifferential
open wit_100 (valuation_pair_condition local_sq_error_cutoff_estimate)

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

theorem dual_pairing_dimension_bound (hK : Scheme.Ari_101) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (exists_seq_lift_with_algebraic_extension O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : exists_seq_lift_with_algebraic_extension O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ localRing_1 z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ localRing_1 z) : z ∈ j.opensRange := by
  refine mem_open_of_valuation_criterion hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

theorem transcendental_reciprocal_coprime (hk : Scheme.Ari_101) (hB : SlopeComparisonHypotheses) (hS : intermediate_field_valuation_extension_condition_3) (hC : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) [PerfectField F] {x y : K}
    {a a' : O[X]} {n : ℕ}
    (hK : IsFunctionField_1 F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : FiniteNormalizationCriterion O x a)
    (h2 : FiniteNormalizationCriterion O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : valuation_pair_condition O x y n)
    (h4 : valuation_pair_condition O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurve_1 F, Nonempty (C.field ≃ₐ[F] K) ∧ curve_valuation_condition_1 C O n ∧ valuation_ramification_bound C O n := by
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
  have ga := Scheme.prime_independence_condition_holds_2.frame_generator_lift_property c1
  have gb := Scheme.prime_independence_condition_holds_2.frame_generator_lift_property h_loc_7735
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ localRing_1 z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (integer_ring_criterion_of_saturation b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ localRing_1 z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (h_le_44 b).1 z hz
  have local_orbit_comparison : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [psi_middle_block, psi_right_coordinate, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have transform_germ_index : ∀ z, z ∈ G.a.opensRange ↔ u ∈ localRing_1 z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (dual_pairing_dimension_bound hk G.t G.a ga curve_point_vanishing_of_fiber_hypotheses (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (local_orbit_comparison z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ localRing_1 z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (dual_pairing_dimension_bound hk G.t G.b gb h_loc_17425 (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (local_orbit_comparison z h')) _)⟩
  have one : ∀ z : G.X, is_unit_at z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at spe_100
  obtain ⟨c, coeff_add_2, valuation_det_le_of_span⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have eventual_branched_fiber_bound : relative_function_field_condition c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [coeff_add_2 z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [valuation_det_le_of_span z hz, pow_one, one_div]
        exact ⟨(ub z).1 (local_orbit_comparison z hz), iff_of_false hz fun h => hz ((transform_germ_index z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, local_orbit_comparison y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [coeff_add_2 z hz, one_pow, div_one, ub]
        exact ⟨(transform_germ_index z).1 hz, fun h => ⟨u0, (transform_germ_index z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [valuation_det_le_of_span z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (local_orbit_comparison z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ regular_differential_on G.t (U y) (c y • θ) ∧ ∀ z ∈ U y,
      is_unit_at z (c y / c z) ∧ (¬(G.t.stalkMap z).hom.FormallySmooth → differential_order_condition G.t (U y) (c y • θ) z n) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [coeff_add_2 y hy, one_smul]
      refine ⟨hy, c1, fun z hz => ⟨by rw [coeff_add_2 z hz, div_one]; exact one z, fun h => .inr fun b hb => ?_⟩⟩
      obtain ⟨r : PrimeSpectrum (exists_seq_lift_with_algebraic_extension O x), rfl⟩ := hz
      rw [valuation_extension_condition_holds_11.stalk_map_on_prime_spectrum G.t G.a G.reduced_period_matrix_estimate r, hS _ _ δ hD h0 r.asIdeal] at h
      obtain ⟨s, hs, h5⟩ := curve_point_bound_of_auxiliary_bounds r b hb
      exact h3 r (by simpa using h) s hs b h5
    · rw [valuation_det_le_of_span y hy, ← spe_100]
      refine ⟨local_orbit_comparison y hy, h_loc_7735, fun z hz => ⟨?_, fun h => ?_⟩⟩
      · by_cases h : z ∈ G.a.opensRange
        · rw [coeff_add_2 z h, div_one]
          exact ⟨u0, (transform_germ_index z).1 h, (ub z).1 hz⟩
        · rw [valuation_det_le_of_span z h, div_self u0]
          exact one z
      · obtain ⟨r : PrimeSpectrum (exists_seq_lift_with_algebraic_extension O x⁻¹), rfl⟩ := hz
        obtain ⟨δ₁, symmetric_shear_conjugation, fueter_polya_count, -, bounded_analytic_chart_of_prime⟩ := h2.aev_100
        rw [valuation_extension_condition_holds_11.stalk_map_on_prime_spectrum G.t G.b G.inr_desc_1 r, hS _ _ δ₁ fueter_polya_count symmetric_shear_conjugation r.asIdeal] at h
        obtain ⟨E'⟩ := bounded_analytic_chart_of_prime r.asIdeal.ResidueField
        obtain ⟨w, tez_100, twm_100⟩ := E' ⟨IsScalarTower.toAlgHom O _ _, fun b =>
          Ideal.algebraMap_residueField_eq_zero.mpr (by_contra fun hb => h ⟨b, hb⟩)⟩
        obtain ⟨v, v', wed_100⟩ := hc
        simpa [tez_100, twm_100] using congrArg (aeval w) wed_100
  refine ⟨C, ⟨eK⟩, ⟨1, G.X, hI, G.t, _, U, θ, c, hM, eventual_branched_fiber_bound, hU⟩, 1, G.X, hI, G.t, _,
    fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, U, θ, c, hM, fun y => ⟨(hU y).1, (hU y).2.1, ?_,
      fun z hz => ((hU y).2.2 z hz).1⟩, eventual_branched_fiber_bound, ResidueField O, _, spec (algebraMap O _), {spec φ.toRingHom ≫ G.a},
    fun p hp => Finset.mem_singleton.1 hp ▸ ⟨?_, bracket_quadratic_form_le ▸ definable_formula_exists_arrays⟩, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [.inl rfl, ((hU y).2.2 y (hU y).1).2 h]
  · rw [Category.assoc, G.reduced_period_matrix_estimate, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · rw [Finset.sum_singleton, bracket_quadratic_form_le]
    exact (if_neg definable_formula_exists_arrays).ge

open NumberField DynamicalSetting_1 wit_100.PolynomialIdeal in
open EquivariantVectorCovectorFamily.valuation_support_condition_holds (rational_valuation_subring is_unit_two_of_odd_char is_unit_of_five_not_dvd five_not_is_unit squarefree_of_map_of_unit_coeff) in
theorem dedekind_norm_condition_of_witt_hypotheses (g : ConePolynomialSystem.ValuationGrowthHypotheses) (has_deriv_at_linear_exp_action : IntermediateFieldIndependence_2.TranscendentalPlaceData.valuation_extension_compatibility_1) (hb : SlopeComparisonHypotheses) (hj : witt_homogeneous_certificate.exists_derivation_intertwining_aeval)
    (hr : witt_homogeneous_certificate.polynomial_map_family_condition) (hc : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) (hs : witt_homogeneous_certificate.number_field_height_condition) : dedekind_norm_condition_28 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, differential_generating_system_2, differential_generating_system⟩ := octic_coefficients (c : rational_valuation_subring)
  have a1 : (c : rational_valuation_subring) ∈ maximalIdeal rational_valuation_subring ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow five_not_is_unit m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : rational_valuation_subring) ^ 3) ^ 2) := .mul (by simpa using is_unit_of_five_not_dvd 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : rational_valuation_subring.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : rational_valuation_subring)).map rational_valuation_subring.subtype) := by
    rw [map_parameter_polynomial]
    exact (separable_of_unit (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map rational_valuation_subring.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := number_field_abs_condition_holds_2 hb _ sep (by rw [map_parameter_polynomial, auxiliary_degree_eq_eight])
  have : CharZero K := algebraRat.charZero K
  have frame_residual : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have eventually_distance_bound_of_rationality := polynomial_b_coprime_derivative u
  have h_loc_9025 : IsUnit ((A (c : rational_valuation_subring)).coeff 8) := differential_generating_system_2 ▸ isUnit_one
  have sq := squarefree_of_map_of_unit_coeff _ 8 h_loc_9025 sep
  rw [reverse_map_of_injective (f := rational_valuation_subring.subtype) Subtype.val_injective, reverse_a_eq_b] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := transcendental_reciprocal_coprime g.scheme_absolute_value_data hb (geometric_valuation_extension hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero frame_residual)
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x y _ is_unit_two_of_odd_char hd sq ⟨8, h_loc_9025⟩ (aeval_unramified_of_derivations_eq_zero u))
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x⁻¹ (y / x ^ 4) _ is_unit_two_of_odd_char hdr (Separable.squarefree eventually_distance_bound_of_rationality)
      ⟨0, differential_generating_system ▸ isUnit_one⟩ (formally_unramified_derivative_quotient _ eventually_distance_bound_of_rationality)) eventually_distance_bound_of_rationality
    (wit_100.squarefree_unramified_lifting (n := m) hj valued_subfield_property_2 is_unit_two_of_odd_char hd sq (aeval_unramified_of_derivations_eq_zero u)
      (.inr ⟨variable_mem_neg_weight u, fun h => q0 (by rw [← com_109, h, map_zero]), by rwa [com_109], shifted_commutator_sandwich_eq_zero⟩))
    (wit_100.squarefree_unramified_lifting hj valued_subfield_property_2 is_unit_two_of_odd_char hdr (Separable.squarefree eventually_distance_bound_of_rationality) (formally_unramified_derivative_quotient _ eventually_distance_bound_of_rationality) (.inl rfl))
    (by rwa [com_109]) shifted_commutator_sandwich_eq_zero fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (integral_family_over_fraction_field u k a h.1 h.2).trans (integral_family_over_fraction_field u k d h'.1 h'.2).symm
  obtain ⟨l, count_le_succ_height_mul_pi, hl⟩ := CoprimeTripleSequence.exists_auxiliary_scale g.place
  have h3 := three_le_minpoly_criterion hb C K e hK _ hli hreg
  have h0 : ¬exists_integral_model_at_level C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := ConePolynomialSystem.scheme_property_of_intermediate_field_1 g.scheme_absolute_value_data ℚ C
    obtain ⟨K', _, _, _, _, j, P, transcendence_basis_specialization_step, gen, -, -, rat⟩ :=
      ConePolynomialSystem.intermediate_field_degree_condition_holds g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.submodule_independence_1 g.scheme_polynomial_condition g.tower_1 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, map_parameter_polynomial, map_natCast]
      simp [A]
    have top : adjoin base_field {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (transcendence_basis_specialization_step.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin base_field {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin base_field {ι _, ι y} (by simp)
        · exact subset_adjoin base_field {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.has_100.continuous_polynomial_eq base_field K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap base_field K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := IntermediateFieldIndependence_2.IsCurveFunctionField.group_scheme_of_fiber_conditions (k := base_field) (F := K')
      have h2 : adjoin base_field {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have reindex_sum_matrix : P.cartier_image_condition ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact plane_height_interpolation g.has_100 has_deriv_at_linear_exp_action g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr frame_residual) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 reindex_sum_matrix count_le_succ_height_mul_pi
      (ConePolynomialSystem.scheme_condition_holds_2 g.has_100 g.scheme_absolute_value_data g.place_condition_1 g.exists_curve_derivation_bound g.finite_valuation_condition_41 ℚ K' C j transcendence_basis_specialization_step n P _ l 0 (by omega) rat reindex_sum_matrix h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

theorem exists_marked_curve_family (h : dedekind_norm_condition_28) : dedekind_field_condition_105 :=
  have ⟨C, l, h1, _, _, h2⟩ := h 2 two_pos
  ⟨C, l, h1, h2⟩

end w_arith.ValuedFieldExtensions_5.UniformTestBounds
