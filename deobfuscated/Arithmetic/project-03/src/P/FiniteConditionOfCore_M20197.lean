module
public import P.CoordinatePowEqSum_M83516
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K] {σ : ValuativeRankOneBounds} {ξ υ : K}
  {x : σ.ChartCoefficientIndex → k}

private theorem triple_invariant_poles_le {A : Isr_100 k K} {s : Fin 3 → K} (h0 : s 0 ∈ galois_double_theta_translate A) (h1 : s 1 ∈ galois_double_theta_translate A)
    (hs0 : s 0 ≠ 0) (hx : triple_invariant s ≠ 0) : (exists_monic_division_degree_bound k (triple_invariant s))⁻ ≤ exists_monic_division_degree_bound k (s 0) + A := by
  have hmul : triple_invariant s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  rw [Finsupp.le_def]
  intro P
  have a := (mem_divisor_space_iff_2 hs0).1 h0 P
  have b := (mem_divisor_space_iff_2 hs1).1 h1 P
  have c := P.valuation_exponent_mul hx hs0
  rw [hmul] at c
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    local_order_eq_valuation_exponent, Finsupp.coe_zero, Pi.zero_apply]
  omega

private theorem regular_at_left_or_right {A : Isr_100 k K} {s : Fin 3 → K} (hs0 : s 0 ≠ 0) (hx : triple_invariant s ≠ 0)
    (he : (exists_monic_division_degree_bound k (triple_invariant s))⁻ = exists_monic_division_degree_bound k (s 0) + A) (P : PadicComplexValuation k K) : derivation_regular_at A (s 0) P ∨ derivation_regular_at A (s 1) P := by
  have hmul : triple_invariant s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  have c := P.valuation_exponent_mul hx hs0
  rw [hmul] at c
  have e := DFunLike.congr_fun he P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    local_order_eq_valuation_exponent, Finsupp.coe_zero, Pi.zero_apply] at e
  unfold derivation_regular_at
  rw [P.valuation_eq_exp_neg_valuation_exponent hs0, P.valuation_eq_exp_neg_valuation_exponent hs1, WithZero.exp_inj, WithZero.exp_inj]
  omega

namespace ValuativeRankOneBounds

private theorem Core.chart_coordinate_mem_section_space (h : Core x) (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x))
    (c : σ.Γ) (j : Fin 3) :
    σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c j ∈ galois_double_theta_translate (((4 : ℕ) : ℤ) • relative_derivation_at k ξ) := by
  have hm := h.section_mem_power_span hc (σ.s c j)
  simp only [section_value, σ.weight_eq_four] at hm
  exact hm

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem Core.monic_section_identity (h : Core x) (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x)) :
    σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base 1) 0 ^ 19 =
      σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.inf 0) *
          σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0 ^ 9 +
        σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.inf 1) *
          σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0 ^ 8 := by
  obtain ⟨mat_106, -, hy⟩ := hc.presentation_derivative_ne_zero
  have hinf := h.inf
  simp only [finite_polynomial_family_condition] at hinf
  obtain ⟨q, hq⟩ := hinf
  have he := congrArg (aevalAeval ξ υ) hq
  rw [map_mul, mat_106.aeval_eq_zero, zero_mul, map_sub, sub_eq_zero] at he
  simp only [map_add, map_mul, map_pow, pow_mul'] at he
  simp only [chart_coordinate, section_value, bivariate_polynomial_value, bivariate_eval_term, σ.weight_infinity, pow_mul']
  have hz := pow_ne_zero σ.eight_times_genus_sub_one hy
  generalize aevalAeval ξ υ (derivative (exists_local_hypersurface_presentation x σ.subfield_degree_condition_holds_1)) ^ σ.eight_times_genus_sub_one = z at hz he ⊢
  field_simp
  linear_combination he

private theorem Core.chart_coordinate_order_bound (h : Core x) (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x))
    (P : PadicComplexValuation k K) :
    0 ≤ P.valuation_pow_degree_le_of_total_degree_le (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0) + 4 * relative_derivation_at k ξ P ∧
      -(P.valuation_pow_degree_le_of_total_degree_le (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0) + 4 * relative_derivation_at k ξ P) ≤ P.valuation_pow_degree_le_of_total_degree_le ξ ∧
      (1 ≤ P.valuation_pow_degree_le_of_total_degree_le (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0) + 4 * relative_derivation_at k ξ P →
        P.valuation_pow_degree_le_of_total_degree_le ξ = -1 ∧ P.valuation_pow_degree_le_of_total_degree_le (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0) + 4 * relative_derivation_at k ξ P = 1) := by
  obtain ⟨mat_106, hsep, -⟩ := hc.presentation_derivative_ne_zero
  have hξ : ξ ≠ 0 := mat_106.transcendental.ne_zero
  have hs0 := hc.ne_zero σ.subfield_degree_condition_holds_1
  have hmul : ξ * σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0 =
      σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 1 := by
    calc ξ * σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0 =
        σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 *
          σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0 := by rw [hc.inherited_polynomial_eq]
      _ = _ := div_mul_cancel₀ _ hs0
  have hs1 : σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 1 ≠ 0 := hmul ▸ mul_ne_zero hξ hs0
  have a := (mem_divisor_space_iff_2 hs0).1 (h.chart_coordinate_mem_section_space hc σ.subfield_degree_condition_holds_1 0) P
  have b := (mem_divisor_space_iff_2 hs1).1 (h.chart_coordinate_mem_section_space hc σ.subfield_degree_condition_holds_1 1) P
  have c := P.valuation_exponent_mul hξ hs0
  rw [hmul] at c
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at a b
  refine ⟨by omega, by omega, fun ho => ?_⟩
  have hnot : ¬σ.valuation_class_condition ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base 0) P := fun hg => by
    have he := h.chart_coordinate_relative_derivation hc hg
    unfold derivation_regular_at at he
    rw [P.valuation_eq_exp_neg_valuation_exponent hs0, WithZero.exp_inj] at he
    simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he
    omega
  have he1 := h.chart_coordinate_relative_derivation hc ((h.section_condition_at_either_base hc P).resolve_left hnot)
  unfold derivation_regular_at at he1
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he1
  have dependent_of_height_axioms := (mem_divisor_space_iff.1 (h.section_mem_power_span hc (σ.inf 0))) P
  have hga := (mem_divisor_space_iff.1 (h.section_mem_power_span hc (σ.inf 1))) P
  simp only [σ.weight_infinity, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at dependent_of_height_axioms hga
  have wed_100 := P.1.map_add (σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.inf 0) *
      σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0 ^ 9)
    (σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.inf 1) *
      σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0 ^ 8)
  rw [← h.monic_section_identity hc, map_pow, map_mul, map_mul, map_pow, map_pow, he1, P.valuation_eq_exp_neg_valuation_exponent hs0] at wed_100
  have hv' := wed_100.trans (max_le_max (mul_le_mul_left dependent_of_height_axioms _) (mul_le_mul_left hga _))
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add,
    le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp] at hv'
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hv'
  have hW : relative_derivation_at k ξ P = P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k P.u ξ) := valuation_expansion_eq hsep P
  have h_loc_23654 : ¬P.1 ξ ≤ 1 := fun hreg => by
    have := (P.valuation_exponent_nonneg _).2 (valuation_derivation_le_one P hreg)
    omega
  have h_loc_23643 : ¬0 ≤ P.valuation_pow_degree_le_of_total_degree_le ξ := fun h0 => h_loc_23654 ((P.valuation_exponent_nonneg ξ).1 h0)
  have has_matrix_derivative_at_ratio : rat_func_derivation k P.u ξ ≠ 0 := fun h0 => by
    rw [h0] at hW
    simp only [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, map_zero, WithZero.log_zero, neg_zero] at hW
    omega
  have hd := valuation_derivative_le P hξ
  rw [P.valuation_eq_exp_neg_valuation_exponent has_matrix_derivative_at_ratio, WithZero.exp_le_exp] at hd
  omega

theorem Core.chart_coordinate_derivation_add_four_smul (h : Core x) (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x)) :
    (∀ P : PadicComplexValuation k K, -1 ≤ P.valuation_pow_degree_le_of_total_degree_le ξ) ∧
      (exists_monic_division_degree_bound k ξ)⁻ = exists_monic_division_degree_bound k (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0) +
        ((4 : ℕ) : ℤ) • relative_derivation_at k ξ := by
  refine ⟨fun P => ?_, Finsupp.ext fun P => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.chart_coordinate_order_bound hc P
    by_cases ho : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0) + 4 * relative_derivation_at k ξ P
    · exact (h2 ho).1.ge
    · omega
  · obtain ⟨h0, h1, h2⟩ := h.chart_coordinate_order_bound hc P
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
      local_order_eq_valuation_exponent, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases ho : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) σ.subfield_degree_condition_holds_1 0) + 4 * relative_derivation_at k ξ P
    · obtain ⟨h3, h4⟩ := h2 ho
      omega
    · omega

theorem Core.finite_condition_of_core (h : Core x) (hk : polynomial_ring_condition k σ.eight_times_genus_sub_one) (hc : PlaneFunctionFieldPresentation ξ υ (padic_auxiliary_polynomial_1 x)) :
    PolynomialValueReconstruction x ξ υ := by
  have hp := h.polynomial_data_of_core hk hc
  obtain ⟨-, hsep, -⟩ := hp.presentation_derivative_ne_zero
  have exists_weighted_homogeneous_monic_relation : ∀ c, (exists_monic_division_degree_bound k (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c))⁻.degree = σ.eight_times_genus_sub_one := fun c => by
    rw [degree_eq_finrank (hp.energy_gap_le_perturbed_norm_sq c).transcendental, ← (hp.energy_gap_le_perturbed_norm_sq c).natDegree_eq, hp.natDegree_eq c]
  have hdx := (derivation_dimension_eq hsep).1
  have hg := σ.two_le
  have h_loc_17065 : prime_matrix_condition_of_siegel_geometry k K = σ.g := by
    have h1 := exists_weighted_homogeneous_monic_relation σ.subfield_degree_condition_holds_1
    rw [hp.inherited_polynomial_eq, (h.chart_coordinate_derivation_add_four_smul hp).2, map_add, total_degree_pderiv_le_4, map_zsmul, hdx, eight_times_genus_sub_one] at h1
    simp only [Nat.cast_ofNat, smul_eq_mul] at h1
    omega
  have hme_109 : ∀ c P, derivation_regular_at (((4 : ℕ) : ℤ) • relative_derivation_at k ξ) (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 0) P ∨
      derivation_regular_at (((4 : ℕ) : ℤ) • relative_derivation_at k ξ) (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 1) P := fun c =>
    regular_at_left_or_right (hp.ne_zero c) (hp.energy_gap_le_perturbed_norm_sq c).transcendental.ne_zero <|
      eq_of_le_of_degree_ge (triple_invariant_poles_le (h.chart_coordinate_mem_section_space hp c 0) (h.chart_coordinate_mem_section_space hp c 1) (hp.ne_zero c)
        (hp.energy_gap_le_perturbed_norm_sq c).transcendental.ne_zero) <| by
        have h1 := exists_weighted_homogeneous_monic_relation c
        simp only [x_coord] at h1
        rw [h1, map_add, total_degree_pderiv_le_4, map_zsmul, hdx, h_loc_17065, eight_times_genus_sub_one]
        simp only [Nat.cast_ofNat, smul_eq_mul]
        omega
  exact
    { integral_basis_comparison := h_loc_17065
      natDegree_eq := hp.natDegree_eq
      exists_chart_for_parameter_fiber := fun c =>
        { mem := h.chart_coordinate_mem_section_space hp c
          free := hme_109 c
          transcendental := (hp.energy_gap_le_perturbed_norm_sq c).transcendental
          adjoin_eq_top_of_consecutive_orders := (hp.energy_gap_le_perturbed_norm_sq c).adjoin_eq_top_of_consecutive_orders
          energy_gap_le_perturbed_norm_sq := hp.energy_gap_le_perturbed_norm_sq c
          degree_condition_2 := by rw [hp.natDegree_eq c]; exact hp.degree_condition_2 c
          valuation_growth_of_transcendental := hp.valuation_growth_of_transcendental c }
      inherited_polynomial_eq := hp.inherited_polynomial_eq
      polynomial_data_eq := hp.polynomial_data_eq
      mem := h.section_mem_power_span hp
      cover := h.section_condition_at_either_base hp
      aeval_unramified_of_derivations_eq_zero := (h.chart_coordinate_derivation_add_four_smul hp).1
      value := h.auxiliary_transform_representation hp }

theorem PolynomialValueReconstruction.exists_integer_basis_of_coeff_bound (h : PolynomialValueReconstruction x ξ υ) {α : Type} [Fintype α] [DecidableEq α] {d w : ℕ} {f : α → σ.FilteredRationalSection}
    {L : α → degree_polynomial_data d → k} (hL : independent_embedding_ranges x f L) (hw : 2 ≤ w) (hf : ∀ a, σ.wt (f a) = w)
    (hcard : Fintype.card α = (2 * w - 1) * (σ.g - 1)) :
    (LinearIndependent k fun a => σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (f a)) ∧
      Submodule.span k (Set.range fun a => σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (f a)) = power_span_1 k ξ w := by
  obtain ⟨mat_106, hsep, -⟩ := h.toPolynomialReconstructionConditions.polynomial_data_of_core.presentation_derivative_ne_zero
  have h_loc_2874 : ∀ a, σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (f a) =
      bivariate_eval_term ξ υ (padic_auxiliary_polynomial_1 x) σ.eight_times_genus_sub_one w (section_polynomial x (f a)) := fun a => by
    simp only [section_value, bivariate_polynomial_value, hf a]
  have hli : LinearIndependent k fun a => σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (f a) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [h_loc_2874] at ht
    rw [← bivariate_eval_sum_smul] at ht
    have h0 : bivariate_eval_term ξ υ (padic_auxiliary_polynomial_1 x) σ.eight_times_genus_sub_one w (∑ a, t a • section_polynomial x (f a)) =
        bivariate_eval_term ξ υ (padic_auxiliary_polynomial_1 x) σ.eight_times_genus_sub_one w 0 := by
      rw [ht]
      simp [bivariate_eval_term]
    rw [mat_106.bivariate_eval_eq_iff_dvd_sub hsep, sub_zero] at h0
    exact congrFun (coefficient_family_condition.coeff_eq_zero_of_dvd_sum (local_presentation_monic x _) hL h0)
  refine ⟨hli, ?_⟩
  have hle : Submodule.span k (Set.range fun a => σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (f a)) ≤
      power_span_1 k ξ w := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
    have hm := h.mem (f a)
    rw [hf a] at hm
    exact hm
  have hg := σ.two_le
  have hrank := finrank_power_span hsep hw (h.integral_basis_comparison ▸ hg)
  rw [h.integral_basis_comparison] at hrank
  have hfin : Module.finrank k (power_span_1 k ξ w) = Fintype.card α := by
    have h_loc_19068 : ((Fintype.card α : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((σ.g : ℤ) - 1) := by
      rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    exact_mod_cast hrank.trans h_loc_19068.symm
  have : FiniteDimensional k (power_span_1 k ξ w) :=
    Module.finite_of_finrank_pos (by rw [hfin, hcard]; exact Nat.mul_pos (by omega) (by omega))
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, hfin])

end ValuativeRankOneBounds

end w_arith.scalar_extension_condition_1
