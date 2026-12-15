import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace controlled_bad_places

def exists_exponential_counting_parameters {R : Type} [CommRing R] (t x y : R) : R :=
  (5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
    (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 -
      ((2 * t - 2) * x - 2 * t) * y

def den {R : Type} [CommRing R] (t x : R) : R := (t - 3) ^ 2 * x ^ 4

theorem coordinate_pow_eq_sum {K : Type} [Field K] (t x y : K) : exists_ring_model_of_galois_rat_func t x y = exists_exponential_counting_parameters t x y / den t x := rfl

theorem map_counting_parameter {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x y : R) :
    φ (exists_exponential_counting_parameters t x y) = exists_exponential_counting_parameters (φ t) (φ x) (φ y) := by
  simp only [exists_exponential_counting_parameters, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem map_denominator {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x : R) :
    φ (den t x) = den (φ t) (φ x) := by
  simp only [den, map_sub, map_mul, map_pow, map_ofNat]

theorem map_101 (κ : Type) [Field κ] (t : ℕ) :
    (theta_coordinate_products (t : ℤ)).map (Int.castRingHom κ) = theta_coordinate_products (t : κ) := by
  simp [theta_coordinate_products]

theorem of_power_series_coeff_neg {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem coeff_zero_mem_weight_filtration {k : Type} [Field k] (q : PowerSeries k) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff 0 = PowerSeries.constantCoeff q := by
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem hahn_order_zero_of_constant_ne_zero {k : Type} [Field k] (q : PowerSeries k)
    (hq : PowerSeries.constantCoeff q ≠ 0) : (HahnSeries.ofPowerSeries ℤ k q).order = 0 := by
  have h0 : (HahnSeries.ofPowerSeries ℤ k q).coeff 0 ≠ 0 := by rw [coeff_zero_mem_weight_filtration]; exact hq
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := of_power_series_coeff_neg q _ hlt
  rw [HahnSeries.coeff_order_eq_zero] at h1
  exact h0 (by rw [h1]; rfl)

theorem specializes_to_endomorphism_polynomial {K : Type} [Field K] [Algebra ℚ K] (t : ℕ) (x y : K) (a b : ℚ)
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (h : point_coordinate_condition j x y a b) (hd : den (t : ℚ) a ≠ 0)
    (hn : exists_exponential_counting_parameters (t : ℚ) a b ≠ 0) :
    (j (exists_ring_model_of_galois_rat_func (algebraMap ℚ K t) x y)).order = 0 ∧
      (j (exists_ring_model_of_galois_rat_func (algebraMap ℚ K t) x y)).coeff 0 = exists_exponential_counting_parameters (t : ℚ) a b / den (t : ℚ) a := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set ι := HahnSeries.ofPowerSeries ℤ ℚ
  set w := (j y).powerSeriesPart with hw
  have hwy : ι w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = ι (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have polynomial_criterion_of_level_bounds : j (algebraMap ℚ K t) = ι (t : PowerSeries ℚ) := by
    simp only [map_natCast]
  have hc0 : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.X) = a := by simp
  set P := exists_exponential_counting_parameters (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X) w
  set Q := den (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X)
  have hP : PowerSeries.constantCoeff P = exists_exponential_counting_parameters (t : ℚ) a b := by
    rw [map_counting_parameter, map_natCast, hc0, hw0]
  have hQ : PowerSeries.constantCoeff Q = den (t : ℚ) a := by
    rw [map_denominator, map_natCast, hc0]
  have h_ne_zero_368 : PowerSeries.constantCoeff Q ≠ 0 := hQ ▸ hd
  have h_le_8739 : j (exists_ring_model_of_galois_rat_func (algebraMap ℚ K t) x y) = ι (P * Q⁻¹) := by
    rw [coordinate_pow_eq_sum, map_div₀, map_counting_parameter j, map_denominator j, polynomial_criterion_of_level_bounds, hxs, ← hwy, ← map_counting_parameter ι, ← map_denominator ι,
      map_mul, div_eq_mul_inv]
    congr 1
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ h_ne_zero_368, map_one]
  have hPQ : PowerSeries.constantCoeff (P * Q⁻¹) = exists_exponential_counting_parameters (t : ℚ) a b / den (t : ℚ) a := by
    rw [map_mul, PowerSeries.constantCoeff_inv, hP, hQ, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [h_le_8739]
    apply hahn_order_zero_of_constant_ne_zero
    rw [hPQ]
    exact div_ne_zero hn hd
  · rw [h_le_8739, coeff_zero_mem_weight_filtration, hPQ]

theorem inv_mem_of_residue_ne_zero {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (hρ : Function.Surjective ρ) (z : V) (hz : ρ z ≠ 0) : (z : K)⁻¹ ∈ V := by
  have exists_det_difference_representation : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have hu : IsUnit z := by
    by_contra hu
    apply hz
    rw [← RingHom.mem_ker, exists_det_difference_representation, IsLocalRing.mem_maximalIdeal]
    exact hu
  obtain ⟨v, wed_100⟩ := hu.exists_right_inv
  have hv' : (z : K) * (v : K) = 1 := by
    have := congrArg Subtype.val wed_100
    simpa using this
  rw [← eq_inv_of_mul_eq_one_right hv']
  exact v.2

theorem finrank_simple_extension_tower {K K' : Type} [Field K] [Field K'] [Algebra ℚ K] [Algebra K K']
    [Algebra ℚ K'] [IsScalarTower ℚ K K'] (x : K) (d n : ℕ) (hx : finrank ℚ⟮x⟯ K = d)
    (hd : 0 < d) (hK : finrank K K' = n) (hn : 0 < n) :
    finrank ℚ⟮algebraMap K K' x⟯ K' = d * n := by
  set E := ℚ⟮x⟯
  haveI : FiniteDimensional E K := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional K K' := Module.finite_of_finrank_pos (by omega)
  have h1 : finrank E K' = d * n := by rw [← Module.finrank_mul_finrank E K K', hx, hK]
  set ι := IsScalarTower.toAlgHom ℚ K K'
  have is_unit_of_matrix_base_change : E.map ι = ℚ⟮algebraMap K K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let f : E →+* ↥(E.map ι) := (ι.toRingHom.comp (algebraMap E K)).codRestrict
    (E.map ι).toSubring (fun z => ⟨z, z.2, rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨z, hz⟩ => ?_⟩
    · apply Subtype.ext
      have := congrArg Subtype.val h
      exact ι.toRingHom.injective this
    · obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨⟨y, hy⟩, rfl⟩
  have h2 : finrank (E.map ι) K' = d * n := by
    rw [← h1]
    symm
    refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f hf) (RingEquiv.refl K') ?_
    ext z
    rfl
  rw [is_unit_of_matrix_base_change] at h2
  exact h2

theorem valuation_reduction_in_tower (b : SlopeComparisonHypotheses) (h_arg_470 : global_absolute_condition) (hyp : global_height_condition_6) (red : abs_growth_of_compatible_specialization)
    (h_arg_3091 : bivariate_degree_of_expansion) (n t : ℕ) (hn : 0 < n) {K0 K' : Type} [Field K0] [Field K']
    [Algebra ℚ K0] [Algebra K0 K'] [Algebra ℚ K'] [IsScalarTower ℚ K0 K'] {x y : K0}
    (hH : HyperellipticLaurentPair (theta_coordinate_products (t : ℚ)) x y) {w : K'}
    (hw : local_expansion_condition n (exists_ring_model_of_galois_rat_func (algebraMap ℚ K0 t) x y) w) (v : FinitePlace ℚ)
    (wed_100 : v (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1) :
    residue_specialization_preserving_finrank K' (2 * n + 1 - n.gcd 4) v.1 := by
  set N : ℤ := 6 * n * ((t : ℤ) * (t + 1) * (3 * t - 1) * (t - 3)) with hN
  have h_le_8635 : v (N : ℚ) = 1 := by
    rw [hN]
    push_cast
    exact wed_100
  have hfac : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (6 : κ) ≠ 0 ∧ (n : κ) ≠ 0 ∧
      (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := by
    intro κ _ h
    rw [hN] at h
    push_cast at h
    obtain ⟨h', hP⟩ := mul_ne_zero_iff.mp h
    obtain ⟨abv_100, hn'⟩ := mul_ne_zero_iff.mp h'
    exact ⟨abv_100, hn', hP⟩
  have hlo_168 : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → PointTransferHypotheses 2 (theta_coordinate_products (t : κ)) := by
    intro κ _ h
    obtain ⟨abv_100, -, hP⟩ := hfac κ h
    exact (b.radical_extension_eq κ t abv_100).1 hP
  have h_mem_1333 : HyperellipticLaurentPair ((theta_coordinate_products (t : ℤ)).map (Int.castRingHom ℚ)) x y := by
    rw [map_101]
    exact hH
  obtain ⟨V, κ, L, _, _, _, ρ, hxV, hyV, hfin, h_loc_9360, h_loc_10644, h_arg_1943⟩ :=
    hyp ℚ K0 (theta_coordinate_products (t : ℤ)) N x y v (fun κ _ h => by
      have hg := hlo_168 κ h
      rw [map_101]
      exact ⟨hg.1, hg.2.1, by rw [hg.2.2.1]; norm_num⟩) h_le_8635 h_mem_1333
  rw [map_101] at h_arg_1943
  obtain ⟨h_loc_9323, h_arg_4032, h_loc_13537⟩ := hfac κ h_loc_9360
  haveI := hfin
  set xV : V := ⟨x, hxV⟩
  set relation_term_self_adjoint_projection : V := ⟨y, hyV⟩
  have h_loc_25062 : ρ xV ≠ 0 := fun h0 => h_loc_10644.2.2.2.1 (RingHom.mem_range.mpr ⟨0, by rw [map_zero, h0]⟩)
  have h_loc_15463 : (t : L) - 3 ≠ 0 := by
    have e : (t : L) - 3 = algebraMap κ L ((t : κ) - 3) := by
      simp only [map_sub, map_natCast, map_ofNat]
    rw [e]
    exact (_root_.map_ne_zero _).mpr (right_ne_zero_of_mul h_loc_13537)
  set double_variable_polynomial : V := den (t : V) xV
  have h_loc_11599 : ρ double_variable_polynomial = den (t : L) (ρ xV) := by
    rw [map_denominator]
    simp only [map_natCast]
  have h_ne_zero_965 : ρ double_variable_polynomial ≠ 0 := by
    rw [h_loc_11599]
    exact mul_ne_zero (pow_ne_zero _ h_loc_15463) (pow_ne_zero _ h_loc_25062)
  have hinv := inv_mem_of_residue_ne_zero ρ h_loc_10644.2.1 double_variable_polynomial h_ne_zero_965
  set definable_iterate_growth_bounds : V := exists_exponential_counting_parameters (t : V) xV relation_term_self_adjoint_projection * ⟨(double_variable_polynomial : K0)⁻¹, hinv⟩
  have h_loc_15630 : ((exists_exponential_counting_parameters (t : V) xV relation_term_self_adjoint_projection : V) : K0) = exists_exponential_counting_parameters (t : K0) x y := by
    have e := map_counting_parameter V.subtype (t : V) xV relation_term_self_adjoint_projection
    simp only [map_natCast] at e
    exact e
  have h_loc_16091 : (double_variable_polynomial : K0) = den (t : K0) x := by
    have e := map_denominator V.subtype (t : V) xV
    simp only [map_natCast] at e
    exact e
  have has_matrix_derivative_at_ratio : (double_variable_polynomial : K0) ≠ 0 := fun h0 => h_ne_zero_965 (by rw [show double_variable_polynomial = 0 from Subtype.ext h0, map_zero])
  have h_ne_zero_128 : (definable_iterate_growth_bounds : K0) = exists_ring_model_of_galois_rat_func (algebraMap ℚ K0 t) x y := by
    show ((exists_exponential_counting_parameters (t : V) xV relation_term_self_adjoint_projection : V) : K0) * (double_variable_polynomial : K0)⁻¹ = _
    rw [h_loc_15630, coordinate_pow_eq_sum, map_natCast, ← h_loc_16091, div_eq_mul_inv]
  have h_loc_3213 : ρ definable_iterate_growth_bounds = exists_ring_model_of_galois_rat_func (algebraMap κ L t) (ρ xV) (ρ relation_term_self_adjoint_projection) := by
    have hmul : definable_iterate_growth_bounds * double_variable_polynomial = exists_exponential_counting_parameters (t : V) xV relation_term_self_adjoint_projection := Subtype.ext (by
      show ((exists_exponential_counting_parameters (t : V) xV relation_term_self_adjoint_projection : V) : K0) * (double_variable_polynomial : K0)⁻¹ * double_variable_polynomial = _
      rw [inv_mul_cancel_right₀ has_matrix_derivative_at_ratio])
    have e : ρ definable_iterate_growth_bounds = ρ (exists_exponential_counting_parameters (t : V) xV relation_term_self_adjoint_projection) / ρ double_variable_polynomial := by
      rw [eq_div_iff h_ne_zero_965, ← map_mul, hmul]
    rw [e, map_counting_parameter, h_loc_11599, coordinate_pow_eq_sum]
    simp only [map_natCast]
  have h_ne_zero_575 : 6 * ((t : κ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 := mul_ne_zero h_loc_9323 h_loc_13537
  have h_loc_12346 := h_arg_3091 κ L L n (t : κ) (ρ xV) (ρ relation_term_self_adjoint_projection) inferInstance h_arg_4032 h_ne_zero_575 h_arg_1943
  obtain ⟨L', _, _, w', hw'⟩ := h_arg_470 L n (ρ definable_iterate_growth_bounds) hn (by rw [h_loc_3213]; exact h_loc_12346.1)
  letI : Algebra κ L' := ((algebraMap L L').comp (algebraMap κ L)).toAlgebra
  haveI : IsScalarTower κ L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_loc_17667 := (h_arg_3091 κ L L' n (t : κ) (ρ xV) (ρ relation_term_self_adjoint_projection) inferInstance h_arg_4032 h_ne_zero_575 h_arg_1943).2 w'
    (by rw [← h_loc_3213]; exact hw')
  exact red ℚ K0 K' κ L L' v.1 V ρ xV definable_iterate_growth_bounds _ n w w' hn h_loc_10644 (by rw [h_ne_zero_128]; exact hw) hw' h_loc_17667

end controlled_bad_places

theorem number_field_valuation_estimate_11 : absolute_height_condition_6 := by
  intro b h_arg_470 exists_etale_chart_auxiliary hyp red h_arg_3091 n t a hn ht ha
  have ht' : (13 : ℚ) ≤ t := by exact_mod_cast ht
  set map_polynomial_family_comp : ℚ := (3 * (t : ℚ) ^ 2 - 10 * t - 1) * (3 * (t : ℚ) ^ 2 + 2 * t + 3) *
    ((t : ℚ) ^ 2 + 10 * t - 3) / (32 * ((t : ℚ) - 1) ^ 3 * ((t : ℚ) + 1) ^ 2) with h_ne_zero_1195
  have h1 : (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (t : ℚ) + 1 ≠ 0 := by intro h; linarith
  have h3 : (t : ℚ) - 3 ≠ 0 := by intro h; linarith
  have h4 : (t : ℚ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h5 : 3 * (t : ℚ) ^ 2 + 6 * t - 1 ≠ 0 := by intro h; nlinarith
  have abv_100 : 3 * (t : ℚ) ^ 2 - 10 * t - 1 ≠ 0 := by intro h; nlinarith
  have h7 : 3 * (t : ℚ) ^ 2 + 2 * t + 3 ≠ 0 := by intro h; nlinarith
  have h_loc_9582 : (t : ℚ) ^ 2 + 10 * t - 3 ≠ 0 := by intro h; nlinarith
  have h_loc_102 : (t : ℚ) ≠ 0 := by intro h; linarith
  have hlo_156 : 3 * (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have hne_101 : map_polynomial_family_comp ≠ 0 := by
    rw [h_ne_zero_1195]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero abv_100 h7) h_loc_9582)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h1)) (pow_ne_zero _ h2))
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact div_ne_zero h5 (mul_ne_zero four_ne_zero h4)
  have hden : controlled_bad_places.den (t : ℚ) a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ ha0)
  have hcov : controlled_bad_places.exists_exponential_counting_parameters (t : ℚ) a map_polynomial_family_comp = controlled_bad_places.den (t : ℚ) a := by
    rw [ha, h_ne_zero_1195]
    unfold controlled_bad_places.exists_exponential_counting_parameters controlled_bad_places.den
    field_simp
    ring
  have hb2 : map_polynomial_family_comp ^ 2 = (theta_coordinate_products (t : ℚ)).eval a := by
    rw [ha, h_ne_zero_1195]
    simp only [theta_coordinate_products, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat, eval_one]
    field_simp
    ring
  have h_loc_20860 : (t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h_loc_102 h2) hlo_156) h3
  obtain ⟨K0, _, _, x, y, hH⟩ := b.intermediate_field_eq ℚ (theta_coordinate_products (t : ℚ))
  have h_loc_15695 : PointTransferHypotheses 2 (theta_coordinate_products (t : ℚ)) := (b.radical_extension_eq ℚ (t : ℚ) (by norm_num)).1 h_loc_20860
  have exists_weighted_homogeneous_monic_relation : 0 < (theta_coordinate_products (t : ℚ)).natDegree := by rw [h_loc_15695.2.2.1]; norm_num
  have hnorm : finrank ℚ⟮x⟯ K0 = 2 :=
    (b.normal ℚ K0 (theta_coordinate_products (t : ℚ)) x y h_loc_15695.1 h_loc_15695.2.1 exists_weighted_homogeneous_monic_relation hH).1
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ :=
    b.radical_field_eq ℚ K0 (theta_coordinate_products (t : ℚ)) x y h_loc_15695.1 h_loc_15695.2.1 exists_weighted_homogeneous_monic_relation hH a map_polynomial_family_comp hne_101 hb2
  have h_le_2579 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_loc_7637 : 6 * ((t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 :=
    mul_ne_zero (by norm_num) h_loc_20860
  have h_le_2037 := h_arg_3091 ℚ K0 K0 n (t : ℚ) x y inferInstance h_le_2579 h_loc_7637 hH
  obtain ⟨K', _, _, w, hw⟩ := h_arg_470 K0 n _ hn h_le_2037.1
  letI : Algebra ℚ K' := ((algebraMap K0 K').comp (algebraMap ℚ K0)).toAlgebra
  haveI : IsScalarTower ℚ K0 K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcg := h_arg_3091 ℚ K0 K' n (t : ℚ) x y inferInstance h_le_2579 h_loc_7637 hH
  obtain ⟨h_loc_11950, co_mul_vec_eq_map_of_real_mul_vec⟩ := controlled_bad_places.specializes_to_endomorphism_polynomial t x y a map_polynomial_family_comp eventually_eq_of_equal_invariants hj0 hden (hcov ▸ hden)
  obtain ⟨j', hj', -, -⟩ := exists_etale_chart_auxiliary ℚ K0 K' n _ w eventually_eq_of_equal_invariants 1 h_le_2579 hw one_ne_zero h_loc_11950
    (by rw [co_mul_vec_eq_map_of_real_mul_vec, hcov, div_self hden, one_pow])
  refine ⟨K', inferInstance, inferInstance, algebraMap K0 K' x, algebraMap K0 K' y, j', map_polynomial_family_comp,
    ?_, ?_, ?_, hcg.2 w hw, ?_⟩
  · have hy := hH.2.1
    rw [← controlled_bad_places.map_101 ℚ t, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] at hy
    rw [← map_pow, hy, Polynomial.aeval_algebraMap_apply]
  · refine ⟨?_, ?_, ?_, hne_101⟩ <;> rw [hj']
    exacts [hj0.1, hj0.2.1, hj0.2.2.1]
  · exact controlled_bad_places.finrank_simple_extension_tower x 2 n hnorm two_pos hw.2.2 hn
  · intro v wed_100
    exact controlled_bad_places.valuation_reduction_in_tower b h_arg_470 hyp red h_arg_3091 n t hn hH hw v wed_100

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
