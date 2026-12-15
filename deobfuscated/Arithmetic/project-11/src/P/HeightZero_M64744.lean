import P.ExistsIntegralMultipleLogBound_M02311
import P.IteratedToBivariateInverse_M21133
import P.NatDegreeResultantLe_M42711
import P.PolynomialTransformDegreeLe_M89522
import P.PolynomialBoundOneLeOne_M99614
import P.PolynomialBoundOneLeOne_M02640
import P.ExistsBoundedSeparableRadical_M79189
import P.ValuationAevalMapLeOne_M99487
import P.ExistsEventualResidueBound_M00168
import P.BivariateToIteratedCoeffCoeff_M73084

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module w_arith.D

private theorem sized_mono {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : Sized_1 P n Λ) (hΛ : Λ ≤ Λ') : Sized_1 P n Λ' :=
  ⟨h.1, fun k => ⟨(h.2 k).1, fun j => ((h.2 k).2 j).trans hΛ⟩⟩

private theorem degree_cost_le_iterate (δ : ℕ) (hδ : 1 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (L + 1) ∧ 0 ≤ ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have analytic_germ_condition_holds : (3 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
  have hp : (27 : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) analytic_germ_condition_holds 3; norm_num at this; linarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) ≤ 2 * ((δ : ℝ) + 2) ^ 3 := by
    push_cast; gcongr; linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_12726 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((2 * δ ^ 3 : ℕ) : ℝ) +
      4 by positivity)
  have hle_124 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) := Real.log_nonneg (by linarith)
  have field_condition_of_matrix_valuation : ((δ : ℝ) + 2) ^ 9 = ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 := by ring
  rw [field_condition_of_matrix_valuation]
  generalize ((δ : ℝ) + 2) ^ 3 = p at *
  generalize Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) = l at *
  generalize ((2 * δ ^ 3 : ℕ) : ℝ) = n at *
  have hu : 1 ≤ L + 1 := by linarith
  generalize L + 1 = u at *
  have hpu : 1 ≤ p * u := by nlinarith
  have hpp : 27 * p ≤ p * p := by nlinarith
  have h_le_861 : p * (p * u + 1) ≤ 2 * (p * p * u) := by nlinarith
  have hl : l ≤ p * p * u / 2 := by nlinarith
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, ?_⟩
  calc n * (p * (p * u + 1) + l) ≤ (2 * p) * (2 * (p * p * u) + p * p * u / 2) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 5 * (p * p * p) * u := by ring

private theorem log_degree_add_log_two_le (e δ : ℕ) (he : e ≤ 2 * δ ^ 2 + δ) :
    Real.log (e + 1) + Real.log 2 ≤ 2 * δ + 2 := by
  have lie_bracket_eq_zero_of_ne : ((e : ℝ) + 1) ≤ 2 * ((δ : ℝ) + 1) ^ 2 := by
    have : (e : ℝ) ≤ 2 * (δ : ℝ) ^ 2 + δ := by exact_mod_cast he
    nlinarith
  have h1 : Real.log (e + 1) ≤ Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
    calc Real.log (e + 1) ≤ Real.log (2 * ((δ : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) lie_bracket_eq_zero_of_ne
      _ = Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (δ : ℝ) + 1 by positivity); linarith
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  linarith

private theorem absorb_additive_height_error (δ : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : c ≤ 2 * δ + 2) :
    ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 6 * A := by
  have h1 : A + c ≤ ((δ : ℝ) + 2) ^ 2 * A := by
    have h0 : (0 : ℝ) ≤ δ := by positivity
    have e : ((δ : ℝ) + 2) ^ 2 * A = A + ((δ : ℝ) ^ 2 + 4 * δ + 3) * A := by ring
    have h2 : ((δ : ℝ) ^ 2 + 4 * δ + 3) * 1 ≤ ((δ : ℝ) ^ 2 + 4 * δ + 3) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  calc ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 4 * (((δ : ℝ) + 2) ^ 2 * A) := by gcongr
    _ = ((δ : ℝ) + 2) ^ 6 * A := by ring

private theorem ht_nonneg_of_number_field {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_zero {K : Type} [Field K] [NumberField K] : AbcStatement_1.ht (0 : K) = 0 := by
  simp [AbcStatement_1.ht, Height.logHeight₁_zero]

theorem integral_multiple_height_bound (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (hδ : G.totalDegree ≤ δ) (hG : HasLargeHeight_1 (MvPolynomial.map i G))
    (hH : ∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (c : K) (hc : c ≠ 0)
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = c • G) (L : ℝ) (hL : 0 ≤ L)
    (h_loc_2879 : ∀ local_congruence_of_intertwining, Real.log (max 1 (house ((G₀.coeff local_congruence_of_intertwining : 𝓞 K) : K))) ≤ L) :
    ∃ (M : ProjectiveImageCriterion K δ (5 * (δ + 2) ^ 9 * (L + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra Alg_100 Ω)
        (C : FixedPairDecomposition Ω)
      (y : Ω) (g : ℕ), M.DifferentialCoordinateSystem i C y ∧ C.place_t_eq_exp_one_of_one_lt ∧ 2 ≤ g ∧ Genus_1 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement_1.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, value_1 (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement_1.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement_1.ht t₀) := by
  have hG' := hG
  obtain ⟨hirr, Ω, _, _, x, y, gg, hx, hgen, hxy, hg2, h_loc_17065⟩ := hG
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* Alg_100 := i.comp (algebraMap (𝓞 K) K) with h_arg_5757
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h => Polynomial.map_injective f hf h
  set F := MvPolynomial.map f G₀ with h_loc_13165
  have h_lt_1145 : F = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [h_loc_13165, h_arg_5757, ← MvPolynomial.map_map, hG₀, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.map_C]
  have h_irred_44 : Irreducible F := by
    rw [h_lt_1145]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero i).mpr hc)).map
        MvPolynomial.C)).mpr hirr
  have h_loc_25091 : MvPolynomial.aeval ![x, y] F = 0 := by rw [h_lt_1145, map_mul, hxy, mul_zero]
  have h_loc_13586 : HasLargeHeight_1 (MvPolynomial.map i (G₀.map (algebraMap (𝓞 K) K))) := by
    rw [MvPolynomial.map_map]
    exact ⟨h_irred_44, Ω, inferInstance, inferInstance, x, y, gg, hx, hgen, h_loc_25091, hg2, h_loc_17065⟩
  have h_le_1119 : 0 < (bivariate_to_iterated_2 G₀).natDegree := by
    have h := nat_degree_pos_of_large_height h_loc_13586
    rwa [bivariate_to_iterated_map, natDegree_map_eq_of_injective
        (fun p q h => Polynomial.map_injective _ halg h)] at h
  have definable_irreducible_chart_criterion : (bivariate_to_iterated_2 F).natDegree = (bivariate_to_iterated_2 G₀).natDegree := by
    rw [h_loc_13165, bivariate_to_iterated_map, natDegree_map_eq_of_injective hfK]
  have prime_bound_le : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]; exact (MvPolynomial.totalDegree_smul_le c G).trans hδ
  have h_le_1458 : (bivariate_to_iterated_2 G₀).natDegree ≤ δ := (iterated_nat_degree_le_total_degree_1 G₀).trans prime_bound_le
  have hδ1 : 1 ≤ δ := h_le_1119.trans_le h_le_1458
  have h_ne_zero_173 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, height_zero] at h
  obtain ⟨e, he, hlead, hsep⟩ := exists_bounded_elimination_degree G₀ i δ prime_bound_le h_irred_44 h_le_1119
  obtain ⟨C, h_le_350, h_mem_1820⟩ := exists_eventual_residue_bound F x y (e : Alg_100) hx hgen h_loc_25091 h_irred_44
  have hxe : x - (e : Ω) ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero.mp h, ← map_natCast (algebraMap Alg_100 Ω) e]
    exact isAlgebraic_algebraMap _
  have h_loc_7726 : C.t = (x - (e : Ω))⁻¹ := by rw [h_le_350, map_natCast]
  have htx : (x - (e : Ω)) * C.t = 1 := by rw [h_loc_7726]; exact mul_inv_cancel₀ hxe
  set g := transform_bivariate_polynomial δ (e : 𝓞 K) G₀ with h_arg_11927
  have h_monic_17 : g.Monic := transform_bivariate_monic δ _ G₀
  have h_loc_11898 : g.natDegree = (bivariate_to_iterated_2 G₀).natDegree := nat_degree_transform_bivariate δ _ G₀
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := degree_coeff_transform_le _ prime_bound_le
  have hsize := log_house_coeff_transform_le G₀ prime_bound_le hL h_loc_2879 he
  set h_loc_5789 : K →+* Ω := (algebraMap Alg_100 Ω).comp i with hφ
  have h_ne_zero_311 : (bivariate_to_iterated_2 G₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt h_le_1119)
  have h_loc_6821 : (bivariate_to_iterated_2 G₀).leadingCoeff.eval₂ (h_loc_5789.comp (algebraMap (𝓞 K) K)) x =
      aeval x ((bivariate_to_iterated_2 G₀).leadingCoeff.map f) := by
    rw [aeval_def, eval₂_map]; rfl
  have h_ne_zero_615 : (bivariate_to_iterated_2 G₀).leadingCoeff.eval₂ (h_loc_5789.comp (algebraMap (𝓞 K) K)) x ≠ 0 := by
    rw [h_loc_6821]; intro h; exact hx ⟨_, (Polynomial.map_ne_zero_iff hf).mpr h_ne_zero_311, h⟩
  set a : Ω := (bivariate_to_iterated_2 G₀).leadingCoeff.eval₂ (h_loc_5789.comp (algebraMap (𝓞 K) K)) x * C.t ^ δ with h_loc_17518
  have ha0 : a ≠ 0 := mul_ne_zero h_ne_zero_615 (pow_ne_zero _ (by rw [h_loc_7726]; exact inv_ne_zero hxe))
  have hax : a ∈ Alg_100⟮x⟯ := by
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [h_loc_6821]; exact algebra_adjoin_le_adjoin Alg_100 {x} (aeval_mem_adjoin_singleton Alg_100 x)
    · rw [h_loc_7726]; exact inv_mem (sub_mem (mem_adjoin_simple_self Alg_100 x)
          (IntermediateField.natCast_mem _ e))
  have exi_115 : MvPolynomial.eval₂ (h_loc_5789.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] F = MvPolynomial.eval₂
        (h_loc_5789.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, h_loc_13165, MvPolynomial.eval₂_map]; rfl
    rw [← h, h_loc_25091]
  have com_102 : value_1 h_loc_5789 C.t (a * y) g = 0 := by
    rw [leading_coeff_eval_of_inverse_shift h_loc_5789 G₀ prime_bound_le h_le_1119 e x y C.t htx, exi_115, mul_zero]
  have hadj : Alg_100⟮C.t, a * y⟯ = ⊤ := by
    have h := adjoin_inverse_shift_and_mul_eq_top x y a (e : Alg_100) hgen ha0 hax
    rwa [← h_le_350] at h
  have trace_bound_of_entry_bounds : Function.Injective (aeval C.t : Alg_100[X] →ₐ[Alg_100] Ω) :=
      transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) =
      eval₂RingHom (h_loc_5789.comp (algebraMap (𝓞 K) K)) C.t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [h_arg_5757, hφ]
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (a * y) = 0 := by
    rw [eval₂_map, hcomp]; exact com_102
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.residue_degree_eq_finrank_of_surjective := by
    rw [natDegree_map_eq_of_injective hfK, h_loc_11898, h_mem_1820, definable_irreducible_chart_criterion]
  have h_loc_10321 := separable_of_adjoin_eq_top C (g.map (mapRingHom f)) (h_monic_17.map _) (a * y) hp0 hpdeg hadj
  rw [Polynomial.map_map] at h_loc_10321
  obtain ⟨h_le_4055, h_le_861, h1, h2, h3⟩ := degree_cost_le_iterate δ hδ1 L hL
  obtain ⟨B, Δ, h_loc_9115, hΔ, h_loc_5852, h_le_869⟩ := multiplicative_zero_locus_criterion g δ
      (((δ : ℝ) + 2) ^ 3 * (L + 1)) h_le_4055 h_monic_17
    (by rw [h_loc_11898]; exact h_le_1119) (by rw [h_loc_11898]; exact h_le_1458) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), trace_bound_of_entry_bounds.comp hfK, h_loc_10321⟩
  obtain ⟨R, h_arg_4646, h_le_1608, h_arg_2475⟩ := exists_bounded_separable_radical Δ (2 * δ ^ 3) _ h_le_861 hΔ h_le_869
  have h_loc_4262 : δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have h_loc_23881 : Sized_1 g (2 * δ ^ 3) (5 * ((δ : ℝ) + 2) ^ 9 * (L + 1)) := by
    refine ⟨by rw [h_loc_11898]; omega, fun k => ⟨?_, fun j => (hsize k j).trans h1⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [h_loc_11898]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  refine ⟨⟨g, B, Δ, R, h_monic_17, by rw [h_loc_11898]; exact h_le_1458, hw, h_loc_9115, hΔ, h_arg_4646, h_le_1608,
    ⟨h_loc_23881, sized_mono h_loc_5852 h2, sized_mono h_le_869 h2, sized_mono h_arg_2475 h3⟩⟩,
    Ω, inferInstance, inferInstance, C, a * y, gg, ⟨com_102, hadj, h_mem_1820.trans (definable_irreducible_chart_criterion.trans h_loc_11898.symm)⟩,
        ?_, hg2, h_loc_17065, ?_⟩
  ·
    intro v wed_100
    have hv' : v.1 (x - algebraMap Alg_100 Ω e) < 1 := by
      rw [h_le_350, map_inv₀] at wed_100; exact (one_lt_inv_iff₀.mp wed_100).2
    have h_loc_12103 : (bivariate_to_iterated_2 F).leadingCoeff.eval (e : Alg_100) ≠ 0 := by
      rw [h_loc_13165, bivariate_to_iterated_map, leadingCoeff_map_of_injective hfK, coe_mapRingHom, eval_natCast_map]
      exact (map_ne_zero_iff f hf).mpr hlead
    have h_loc_21186 : ((bivariate_to_iterated_2 F).map (evalRingHom (e : Alg_100))).Separable := by
      have h := hsep.map (f := i)
      rw [Polynomial.map_map, Polynomial.map_map] at h
      rw [h_loc_13165, bivariate_to_iterated_map, Polynomial.map_map]
      convert h using 2
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [h_arg_5757]
    have h := separable_specialization_bound F x y (e : Alg_100) hgen h_loc_25091 h_loc_12103 h_loc_21186 v hv'
    rw [h_le_350, map_inv₀, h, ← WithZero.exp_neg, neg_neg]
  ·
    intro P hP j
    have exists_ad_nilpotent_eigenvector_of_row_pairings := plane_point_coordinate_height_bound G δ H hδ hH P hP (specialized_polynomial_ne_zero hG' (P 0)) j
    by_cases hPe : P 0 = (e : K)
    · left
      have h0 : AbcStatement_1.ht (P 0) ≤ 2 * δ + 2 := by
        have h := height_nat_add_inv_le e (0 : K)
        rw [inv_zero, add_zero, height_zero, zero_add] at h
        rw [hPe]; linarith [log_degree_add_log_two_le e δ he]
      exact exists_ad_nilpotent_eigenvector_of_row_pairings.trans (absorb_additive_height_error δ (by linarith) h0)
    · right
      have hsub : P 0 - (e : K) ≠ 0 := sub_ne_zero.mpr hPe
      refine ⟨(P 0 - e)⁻¹, (bivariate_to_iterated_2 G₀).leadingCoeff.eval₂
          ((RingHom.id K).comp (algebraMap (𝓞 K) K)) (P 0) *
        (P 0 - e)⁻¹ ^ δ * P 1, ?_, ?_⟩
      · have hP' : ![P 0, P 1] = P := by ext k; fin_cases k <;> rfl
        have h_loc_5497 : MvPolynomial.eval₂ ((RingHom.id K).comp (algebraMap (𝓞 K) K)) ![P 0, P 1]
            G₀ = 0 := by
          rw [hP', RingHom.id_comp, ← MvPolynomial.eval_map, hG₀, MvPolynomial.smul_eval, hP,
              mul_zero]
        show value_1 (RingHom.id K) _ _ g = 0
        rw [leading_coeff_eval_of_inverse_shift (RingHom.id K)        G₀ prime_bound_le h_le_1119 e (P 0) (P 1) _ (mul_inv_cancel₀ hsub),
            h_loc_5497, mul_zero]
      · have hP0 : P 0 = (e : K) + ((P 0 - e)⁻¹)⁻¹ := by rw [inv_inv]; ring
        have h0 : AbcStatement_1.ht (P 0) ≤ AbcStatement_1.ht (P 0 - e)⁻¹ + (2 * δ + 2) := by
          have h := height_nat_add_inv_le e (P 0 - e)⁻¹
          rw [← hP0] at h; linarith [log_degree_add_log_two_le e δ he]
        have hA : 1 ≤ H + 1 + AbcStatement_1.ht (P 0 - e)⁻¹ := by linarith [ht_nonneg_of_number_field (P 0 - e)⁻¹]
        calc AbcStatement_1.ht (P j) ≤ ((δ : ℝ) + 2) ^ 4 * (H + 1 + AbcStatement_1.ht (P 0)) := exists_ad_nilpotent_eigenvector_of_row_pairings
          _ ≤ ((δ : ℝ) + 2) ^ 4 * ((H + 1 + AbcStatement_1.ht (P 0 - e)⁻¹) + (2 * δ + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := absorb_additive_height_error δ hA le_rfl

end ExplicitBounds_1.NumberFieldPlaces_1
