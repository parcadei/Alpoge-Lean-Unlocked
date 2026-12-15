module
public import P.PolynomialDataOfCore_M03898
public import P.CoeffLeDegreeOfNonneg_M60464
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K]

structure MinimalPolynomialConditions (ξ s : K) (π : k[X]) (d : ℕ) {r : ℕ} (a : Fin r → k) : Prop where
  curve_polynomial_of_transcendental : 2 ≤ prime_matrix_condition_of_siegel_geometry k K
  valuation_growth_of_transcendental : valuation_tuple_condition k ξ
  ne_zero : s ≠ 0
  negative_part_eq_add_four_smul : (exists_monic_division_degree_bound k ξ)⁻ = exists_monic_division_degree_bound k s + ((4 : ℕ) : ℤ) • relative_derivation_at k ξ
  aeval_unramified_of_derivations_eq_zero : ∀ P : PadicComplexValuation k K, -1 ≤ P.valuation_pow_degree_le_of_total_degree_le ξ
  monic : π.Monic
  natDegree_eq : π.natDegree = d
  pos : 0 < d
  injective : Function.Injective a
  branch : ∀ P : PadicComplexValuation k K, P.1 ξ ≤ 1 → (∀ i, P.ev (aeval ξ π) ≠ a i) →
    P.valuation_pow_degree_le_of_total_degree_le (aeval ξ π - algebraMap k K (P.ev (aeval ξ π))) = 1

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_exponent_prod (P : PadicComplexValuation k K) {ι : Type} (u : Finset ι) (f : ι → K) :
    (∀ i ∈ u, f i ≠ 0) → P.valuation_pow_degree_le_of_total_degree_le (∏ i ∈ u, f i) = ∑ i ∈ u, P.valuation_pow_degree_le_of_total_degree_le (f i) := by
  classical
  refine Finset.induction_on u (fun _ => by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]) ?_
  intro j u hj ih hf
  have hj0 := hf j (Finset.mem_insert_self j u)
  have hu : ∀ i ∈ u, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert hj, Finset.sum_insert hj, P.valuation_exponent_mul hj0 (Finset.prod_ne_zero_iff.2 hu), ih hu]

private theorem negative_part_apply_1 (f : K) (P : PadicComplexValuation k K) : (exists_monic_division_degree_bound k f)⁻ P = max (-P.valuation_pow_degree_le_of_total_degree_le f) 0 := by
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, local_order_eq_valuation_exponent]

private theorem positive_part_principal_apply (f : K) (P : PadicComplexValuation k K) : (exists_monic_division_degree_bound k f)⁺ P = max (P.valuation_pow_degree_le_of_total_degree_le f) 0 := by
  simp only [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, local_order_eq_valuation_exponent]

omit [Mie_100 k K] in
private theorem transcendental_sub_scalar {t : K} (ht : Transcendental k t) (b : k) :
    Transcendental k (t - algebraMap k K b) := by
  rw [transcendental_iff_not_mem_range] at ht ⊢
  rintro ⟨c, hc⟩
  exact ht ⟨c + b, by rw [map_add, hc, sub_add_cancel]⟩

private theorem valuation_exponent_eval_sub_scalar {x : K} {π : k[X]}
    (hπ : 0 < π.natDegree) (P : PadicComplexValuation k K) (hP : P.valuation_pow_degree_le_of_total_degree_le x = -1) (b : k) :
    P.valuation_pow_degree_le_of_total_degree_le (aeval x π - algebraMap k K b) = -π.natDegree := by
  have e := congrArg (fun D : Isr_100 k K => D P) (pole_divisor_aeval (π := π - C b) x (by rwa [natDegree_sub_C]))
  simp only [negative_part_apply_1, Finsupp.smul_apply, smul_eq_mul, map_sub, aeval_C, natDegree_sub_C, hP] at e
  have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
  rw [neg_neg, max_eq_left zero_le_one, mul_one] at e
  omega

variable [CharZero k] {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [Mie_100 k K] in
theorem MinimalPolynomialConditions.eval_of_nested_relation (h : MinimalPolynomialConditions ξ s π d a) : aeval ξ (derivative π) ≠ 0 := by
  have hd : derivative π ≠ 0 := fun e => by
    have := Polynomial.derivative_eq_zero.1 e
    have := h.pos
    rw [h.natDegree_eq] at *
    omega
  exact fun e => h.valuation_growth_of_transcendental.1 ⟨_, hd, e⟩

theorem MinimalPolynomialConditions.nonzero_power_span_multiplier (h : MinimalPolynomialConditions ξ s π d a) (hm : r * d ≤ m) (hw : w + 1 = 4 * m)
    (hη : η * aeval ξ (derivative π) = (∏ i, (aeval ξ π - algebraMap k K (a i))) * s ^ m) :
    η ≠ 0 ∧ η ∈ power_span_1 k ξ w ∧ ∀ (P : PadicComplexValuation k K) (i : Fin r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
      P.valuation_pow_degree_le_of_total_degree_le η + w * relative_derivation_at k ξ P = 1 := by
  have hξ := h.valuation_growth_of_transcendental
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  set t := aeval ξ π with h_arg_6956
  have trace_bound_of_entry_bounds : Transcendental k t := (transcendental_aeval_and_finrank hξ.1 hπ).1
  have hdt : rat_func_derivation k ξ t = aeval ξ (derivative π) := by
    rw [h_arg_6956, Derivation.map_aeval, rat_func_derivation_self_1 hξ, smul_eq_mul, mul_one]
  have polynomial_criterion_of_level_bounds : valuation_tuple_condition k t := (parameter_iff_derivation_ne_zero hξ).2 (hdt ▸ h.eval_of_nested_relation)
  have hsub : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    transcendental_iff_not_mem_range.1 trace_bound_of_entry_bounds ⟨c, (sub_eq_zero.1 e).symm⟩
  have height_bound_prod : ∏ i, (t - algebraMap k K (a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hsub _
  have hlt_103 : η ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hη
    exact mul_ne_zero height_bound_prod (pow_ne_zero _ h.ne_zero) hη.symm
  have key : ∀ P : PadicComplexValuation k K, P.valuation_pow_degree_le_of_total_degree_le η + w * relative_derivation_at k ξ P =
      ∑ i, P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k K (a i)) + m * max (-P.valuation_pow_degree_le_of_total_degree_le ξ) 0 - order_at_place k t P := by
    intro P
    have e1 := congrArg P.valuation_pow_degree_le_of_total_degree_le hη
    rw [P.valuation_exponent_mul hlt_103 h.eval_of_nested_relation, P.valuation_exponent_mul height_bound_prod (pow_ne_zero _ h.ne_zero),
      valuation_exponent_prod P _ _ fun i _ => hsub _, ← zpow_natCast, P.valuation_exponent_zpow_1] at e1
    have e2 := congrArg (fun D : Isr_100 k K => D P) (relative_derivation_change hξ polynomial_criterion_of_level_bounds)
    simp only [Finsupp.add_apply, local_order_eq_valuation_exponent, valuation_expansion_eq polynomial_criterion_of_level_bounds, hdt] at e2
    have spe_100 := congrArg (fun D : Isr_100 k K => D P) h.negative_part_eq_add_four_smul
    simp only [negative_part_apply_1, Finsupp.add_apply, Finsupp.smul_apply, local_order_eq_valuation_exponent, smul_eq_mul] at spe_100
    have hw' : (w : ℤ) + 1 = 4 * m := by exact_mod_cast hw
    linear_combination e1 + e2 - (m : ℤ) * spe_100 + relative_derivation_at k ξ P * hw'
  have main : ∀ P : PadicComplexValuation k K, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le η + w * relative_derivation_at k ξ P ∧
      ∀ i, P.1 (t - algebraMap k K (a i)) < 1 → P.valuation_pow_degree_le_of_total_degree_le η + w * relative_derivation_at k ξ P = 1 := by
    intro P
    rw [key P]
    rcases le_or_gt (P.1 ξ) 1 with hx1 | hx1
    · have hN : max (-P.valuation_pow_degree_le_of_total_degree_le ξ) 0 = 0 := by
        have := (P.valuation_exponent_nonneg ξ).2 hx1
        omega
      have mem_base_of_mem_dvr_localizations : P.1 t ≤ 1 := valuation_aeval_le_one_of_le_one_1 P hx1 π
      set c := P.ev t with h_arg_3144
      have hc := P.from_spec_eval_of_is_affine_open mem_base_of_mem_dvr_localizations
      have he := (P.valuation_factor_pos_of_finite (hsub c)).2 hc
      have hD : order_at_place k t P = P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k K c) - 1 := by
        have := (valuation_derivative_eq_sub_one P (hsub c) (by exact_mod_cast he.ne')).2
        rwa [map_sub, Derivation.map_algebraMap, sub_zero] at this
      have hreg : ∀ i, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k K (a i)) := fun i =>
        (P.valuation_exponent_nonneg _).2 ((P.1.map_sub _ _).trans (max_le mem_base_of_mem_dvr_localizations (valuation_algebra_map_le_one_3 P _)))
      have hat : ∀ j, c = a j →
          ∑ i, P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k K (a i)) = P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k K c) := by
        intro j hj
        rw [Finset.sum_eq_single j, hj]
        · intro i _ hij
          have eva_108 : a j - a i ≠ 0 := sub_ne_zero.2 fun e => hij (h.injective e).symm
          have e : t - algebraMap k K (a i) = algebraMap k K (a j - a i) + (t - algebraMap k K c) := by
            rw [hj, map_sub]
            ring
          have wed_100 : P.1 (t - algebraMap k K (a i)) = 1 := by
            rw [e, P.1.map_add_eq_of_lt_left (by rw [P.2.2 _ eva_108]; exact hc), P.2.2 _ eva_108]
          simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, wed_100]
        · simp
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases hc' : ∃ j, c = a j
        · obtain ⟨j, hj⟩ := hc'
          rw [hat j hj, hN, hD]
          omega
        · simp only [not_exists] at hc'
          have h1 := h.branch P hx1 hc'
          rw [hD, h1, hN]
          simpa using Finset.sum_nonneg fun i _ => hreg i
      · rw [hat i (P.eval_eq_quadratic_remainder hi), hN, hD]
        omega
    · have hneg : P.valuation_pow_degree_le_of_total_degree_le ξ < 0 := by
        by_contra hc
        exact (not_le.2 hx1) ((P.valuation_exponent_nonneg ξ).1 (not_lt.1 hc))
      have hx := h.aeval_unramified_of_derivations_eq_zero P
      have hxe : P.valuation_pow_degree_le_of_total_degree_le ξ = -1 := by omega
      have hp : ∀ b : k, P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k K b) = -d := fun b => by
        rw [valuation_exponent_eval_sub_scalar hπ P hxe b, h.natDegree_eq]
      have hD : order_at_place k t P = -d - 1 := by
        have exc_101 : t ≠ 0 := by simpa using hsub 0
        have h_loc_19803 : P.valuation_pow_degree_le_of_total_degree_le t = -d := by simpa using hp 0
        have := (valuation_derivative_eq_sub_one P exc_101 (by rw [h_loc_19803]; push_cast; exact neg_ne_zero.2 (Nat.cast_ne_zero.2 h.pos.ne'))).2
        rw [order_at_place, this, h_loc_19803]
      have hm' : (r : ℤ) * d ≤ m := by exact_mod_cast hm
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, hxe]
      refine ⟨by norm_num; nlinarith, fun i hi => ?_⟩
      have := (P.valuation_factor_pos_of_finite (hsub _)).2 hi
      rw [hp] at this
      omega
  refine ⟨hlt_103, ?_, fun P i hi => (main P).2 i hi⟩
  rw [power_span_1, mem_divisor_space_iff_2 hlt_103]
  intro P
  have := (main P).1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  linarith

omit [CharZero k] in
theorem MinimalPolynomialConditions.exists_nearby_value_with_bounded_finset (h : MinimalPolynomialConditions ξ s π d a) (b : k) :
    aeval ξ π - algebraMap k K b ≠ 0 ∧
      (exists_monic_division_degree_bound k (aeval ξ π - algebraMap k K b))⁺.degree = ((8 * prime_matrix_condition_of_siegel_geometry k K - 8) * d : ℕ) ∧
      (∀ P : PadicComplexValuation k K, P.valuation_pow_degree_le_of_total_degree_le (aeval ξ π - algebraMap k K b) ≤ ((8 * prime_matrix_condition_of_siegel_geometry k K - 8) * d : ℕ)) ∧
      Finite {P : PadicComplexValuation k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ∧
      Nat.card {P : PadicComplexValuation k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ≤ (8 * prime_matrix_condition_of_siegel_geometry k K - 8) * d := by
  have hξ := h.valuation_growth_of_transcendental
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  obtain ⟨trace_bound_of_entry_bounds, hfin⟩ := transcendental_aeval_and_finrank hξ.1 hπ
  have hs := transcendental_sub_scalar trace_bound_of_entry_bounds b
  have eq_zero_of_rat_mul_integral : aeval ξ π - algebraMap k K b ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have exists_weighted_homogeneous_monic_relation : (finrank k⟮ξ⟯ K : ℤ) = 8 * prime_matrix_condition_of_siegel_geometry k K - 8 := by
    rw [← degree_eq_finrank hξ.1, h.negative_part_eq_add_four_smul, map_add, total_degree_pderiv_le_4, zero_add, map_zsmul, (derivation_dimension_eq hξ).1, smul_eq_mul]
    push_cast
    ring
  have hg := h.curve_polynomial_of_transcendental
  have hrank : finrank k⟮aeval ξ π⟯ K = (8 * prime_matrix_condition_of_siegel_geometry k K - 8) * d := by
    have : finrank k⟮ξ⟯ K = 8 * prime_matrix_condition_of_siegel_geometry k K - 8 := by omega
    rw [hfin, h.natDegree_eq, this, mul_comm]
  have h_loc_21705 : finrank k⟮aeval ξ π - algebraMap k K b⟯ K = (8 * prime_matrix_condition_of_siegel_geometry k K - 8) * d := by
    have e : k⟮aeval ξ π - algebraMap k K b⟯ = k⟮aeval ξ π⟯ := by
      rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
    rw [e, hrank]
  set f := aeval ξ π - algebraMap k K b with h_arg_849
  have hsupp : {P : PadicComplexValuation k K | P.1 f < 1} ⊆ ((exists_monic_division_degree_bound k f)⁺.support : Set (PadicComplexValuation k K)) := by
    intro P hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, positive_part_principal_apply]
    have := (P.valuation_factor_pos_of_finite eq_zero_of_rat_mul_integral).2 hP
    omega
  have hcard : ((exists_monic_division_degree_bound k f)⁺.support.card : ℤ) ≤ (exists_monic_division_degree_bound k f)⁺.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := Finsupp.mem_support_iff.1 hP
    rw [positive_part_principal_apply] at this ⊢
    push_cast
    omega
  refine ⟨eq_zero_of_rat_mul_integral, by rw [positive_divisor_degree_eq_finrank hs, h_loc_21705], fun P => hrank ▸ order_sub_const_le_finrank trace_bound_of_entry_bounds P b,
    ((exists_monic_division_degree_bound k f)⁺.support.finite_toSet.subset hsupp).to_subtype, ?_⟩
  have hmono : Nat.card {P : PadicComplexValuation k K // P.1 f < 1} ≤ (exists_monic_division_degree_bound k f)⁺.support.card := by
    have := Nat.card_mono (exists_monic_division_degree_bound k f)⁺.support.finite_toSet hsupp
    rw [Nat.card_coe_set_eq (s := ((exists_monic_division_degree_bound k f)⁺.support : Set (PadicComplexValuation k K))), Set.ncard_coe_finset] at this
    exact this
  have hd : (exists_monic_division_degree_bound k f)⁺.degree = (((8 * prime_matrix_condition_of_siegel_geometry k K - 8) * d : ℕ) : ℤ) := by rw [positive_divisor_degree_eq_finrank hs, h_loc_21705]
  have : ((exists_monic_division_degree_bound k f)⁺.support.card : ℤ) ≤ (((8 * prime_matrix_condition_of_siegel_geometry k K - 8) * d : ℕ) : ℤ) := hd ▸ hcard
  exact hmono.trans (by exact_mod_cast this)

end w_arith.scalar_extension_condition_1
