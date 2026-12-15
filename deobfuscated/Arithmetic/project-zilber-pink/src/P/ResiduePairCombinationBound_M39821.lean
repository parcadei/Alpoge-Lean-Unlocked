module
public import P.ExistsEventuallyZeroProfileMass_M12837
public import P.FgAdjoinAndIsTranscendenceBasis_M82163
public import P.OneLtAndLtPrimeOfMem_M51629
public import P.NonnegativeFamilyBoundAdd_M59085
public import P.DenMulMatrixEqOne_M29024
public import P.MeasurableBoundedOfFamilyBound_M68917

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem residue_pair_combination_bound (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : nonnegative_function_family_bound n A)
    (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, nonnegative_function_family_bound n (combine_residue_coordinates_with_add_hom j)) (h_loc_7048 : ∀ j, nonnegative_function_family_bound n (relation_idempotent_presentation j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ)
    (h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, C m μ < A m μ → relation_idempotent_presentation j m μ + ρ j m μ ≤ combine_residue_coordinates_with_add_hom j m μ)
    (h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, ρ j m μ ≤ t ∧ t ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), local_family_condition p δ' (combined_weight_family p n A C ρ) U →
      ∀ s : OnePoint (ZMod p), dist ((modular_event_scalar S n N' U A C E₁ E₂).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)) (projective_residue_weight S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * sum_100 p n (A - C) (A - C)) + δ := by
  obtain ⟨mem_top_of_mem_bot, hBA⟩ := hA.2.1
  have h_lt_325 : 0 ≤ (rea_101 p).real Set.univ := measureReal_nonneg
  have hK0 : 0 ≤ 2 * (p : ℝ) * mem_top_of_mem_bot + (p : ℝ) ^ 2 := by positivity
  have hD : 0 < (n : ℝ) * (2 * (p : ℝ) * mem_top_of_mem_bot + (p : ℝ) ^ 2) * (rea_101 p).real Set.univ + 1 := by positivity
  refine ⟨min 1 (δ ^ 2 / ((n : ℝ) * (2 * (p : ℝ) * mem_top_of_mem_bot + (p : ℝ) ^ 2) * (rea_101 p).real Set.univ + 1)),
    lt_min one_pos (by positivity), ?_⟩
  intro δ' prime_measure_eq_3 h_le_6382 ι _ U hU s
  have h_le_523 : δ' ≤ 1 := h_le_6382.trans (min_le_left _ _)
  have h_le_2491 := (le_div_iff₀ hD).1 (h_le_6382.trans (min_le_right _ _))
  obtain ⟨hpos, hUI, hγ⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  obtain ⟨h_loc_6669, pairwise_disjoint_1, hUc, -, h_loc_15796⟩ := hU
  have hφ := disjoint_partition_estimate hC h_loc_6669 pairwise_disjoint_1 hpos hUc hAC
  have hlo_133 := (disjoint_family_estimate S hW hN' hE h_loc_6669 pairwise_disjoint_1 hUI (indexed_profile_mass n U A C) hγ hφ).2.2.1 s
  have hu1 : (N'.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))
  have hsC := piecewise_profile_of_indexed_mass (n := n) pairwise_disjoint_1 hpos hUc hAC
  have e1 : (fun m μ => piecewise_weighted_profile n U (indexed_profile_mass n U A C) (combine_profiles n U A C) m μ + weighted_set_profile U (indexed_profile_mass n U A C) m μ -
      (N'.card : ℝ≥0)⁻¹ * weighted_set_profile U (indexed_profile_mass n U A C) m μ) =
      fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * weighted_set_profile U (indexed_profile_mass n U A C) m μ := by
    funext m μ
    rw [hsC, tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu1)]
  have e2 : (fun m μ => piecewise_weighted_profile n U (indexed_profile_mass n U A C) (combine_profiles n U A C) m μ +
      (N'.card : ℝ≥0)⁻¹ * weighted_set_profile U (indexed_profile_mass n U A C) m μ) =
      fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * weighted_set_profile U (indexed_profile_mass n U A C) m μ := by
    funext m μ
    rw [hsC]
  unfold modular_event_scalar
  rw [hlo_133, e1, e2]
  have htm : ∀ m, Measurable (weighted_set_profile U (indexed_profile_mass n U A C) m) := measurable_weighted_set_profile h_loc_6669 _
  have h_le_5982 : ∀ m μ, weighted_set_profile U (indexed_profile_mass n U A C) m μ ≤ A m μ - C m μ := weighted_profile_le_sub pairwise_disjoint_1 hpos
  have h_loc_19839 : ∀ m μ, μ ∉ ima_100 p → weighted_set_profile U (indexed_profile_mass n U A C) m μ = 0 :=
    fun m μ hμ => weighted_profile_zero_outside _ m fun i hi => hμ (hUI i hi)
  have height_comparison_of_auxiliary_hypotheses : ∀ m, n ≤ m → weighted_set_profile U (indexed_profile_mass n U A C) m = 0 := fun m hm => by
    funext μ
    simp [weighted_set_profile, hγ m hm]
  have hA' := local_number_field_valuation_condition_1.measurable_profile_difference_estimate hA hC hAC htm h_le_5982 h_loc_19839 height_comparison_of_auxiliary_hypotheses (s := 1 - (N'.card : ℝ≥0)⁻¹) tsub_le_self
  have hC' := local_number_field_valuation_condition_1.measurable_profile_difference_estimate hA hC hAC htm h_le_5982 h_loc_19839 height_comparison_of_auxiliary_hypotheses hu1
  have hd := residue_distance_sq S hA' hC' hA hC hE s
  have bounded_rename_monomial_mul_var : ∀ {a : ℕ → ℝ → ℝ≥0}, nonnegative_function_family_bound n a → ∀ i, PrimeIntegrals_1.entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (a i) μ : ℝ)) :=
    fun ha i => PrimeIntegrals_1.local_mean_of_bounded_measurable (ha.1 i) (fun μ _ => ha.2.1.choose_spec i μ)
  have h_loc_7315 : ∀ i, PrimeIntegrals_1.entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p ((A - C) i) μ : ℝ)) :=
    fun i => PrimeIntegrals_1.local_mean_of_bounded_measurable ((hA.1 i).sub (hC.1 i)) (fun μ _ => tsub_le_self.trans (hBA i μ))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i < n, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p ((fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * weighted_set_profile U (indexed_profile_mass n U A C) m μ) i))
        (com_125.mat_100 p (A i)) +
      summable_on_cone_of_polynomial_bound p (com_125.mat_100 p ((fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * weighted_set_profile U (indexed_profile_mass n U A C) m μ) i))
        (com_125.mat_100 p (C i)) ≤
      2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 * pri_101 p (com_125.mat_100 p ((A - C) i)) (com_125.mat_100 p ((A - C) i)) +
        δ' * (2 * (p : ℝ) * mem_top_of_mem_bot + (p : ℝ) ^ 2) * (rea_101 p).real Set.univ := by
    intro i hi
    have evr_100 := local_number_field_valuation_condition_1.prime_integral_condition_sq ((bounded_rename_monomial_mul_var hA' i).fg_adjoin_and_is_transcendence_basis (bounded_rename_monomial_mul_var hA i))
    have blm_100 := local_number_field_valuation_condition_1.prime_integral_condition_sq ((bounded_rename_monomial_mul_var hC' i).fg_adjoin_and_is_transcendence_basis (bounded_rename_monomial_mul_var hC i))
    have def_100 := ((h_loc_7315 i).mul (h_loc_7315 i)).expansion_const_mul (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2)
    have par_102 : PrimeIntegrals_1.entries_mem_product_coordinate_model (fun _ : ℝ => δ' * (2 * (p : ℝ) * mem_top_of_mem_bot + (p : ℝ) ^ 2)) :=
      ⟨measurable_const, _, fun _ => le_abs_self _⟩
    simp only [summable_on_cone_of_polynomial_bound, pri_101]
    rw [PrimeIntegrals_1.integral_add_eq_integral_sum evr_100 blm_100]
    calc _ ≤ ∫ μ, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
            ((com_125.mat_100 p ((A - C) i) μ : ℝ) * (com_125.mat_100 p ((A - C) i) μ : ℝ)) +
            δ' * (2 * (p : ℝ) * mem_top_of_mem_bot + (p : ℝ) ^ 2)) ∂rea_101 p := by
          refine integral_mono (evr_100.add blm_100).integrable_comp_measurable (def_100.add par_102).integrable_comp_measurable fun μ => ?_
          dsimp only
          by_cases hμ : μ ∈ ima_100 p
          · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
            obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hUc.symm ▸ hμ : μ ∈ ⋃ i, U i)
            have hμ0 := hpos j μ hj
            have hμp := (one_lt_and_lt_prime_of_mem hW hμ).2
            have hCA := (hAC i μ hμ).1
            have hw : ((A i μ : ℝ) - C i μ) / μ - δ' ≤ (indexed_profile_mass n U A C i j : ℝ) := by
              rcases le_or_gt (((A i μ : ℝ) - C i μ) / μ - δ') 0 with h | h
              · exact h.trans (NNReal.coe_nonneg _)
              · refine Real.toNNReal_le_iff_le_coe.1 ?_
                unfold indexed_profile_mass
                simp only [hi, ↓reduceIte]
                have : Nonempty (U j) := ⟨⟨μ, hj⟩⟩
                refine le_ciInf fun x => ?_
                have hx := x.2
                have h_loc_17539 := hUI j hx
                have hx0 := hpos j x hx
                have ho := h_loc_15796 (Sum.inl ⟨i, hi⟩) j μ hj x hx
                simp only [combined_weight_family, Sum.elim_inl, Set.indicator_of_mem hμ, Set.indicator_of_mem h_loc_17539] at ho
                rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div, NNReal.coe_sub (hAC i x h_loc_17539).1,
                  Real.coe_toNNReal _ hx0.le]
                have := (abs_le.1 ho).2
                linarith
            have h_loc_432 : ((A i μ : ℝ) - C i μ) - (indexed_profile_mass n U A C i j : ℝ) * μ ≤ δ' * μ := by
              have := mul_le_mul_of_nonneg_right hw hμ0.le
              rw [sub_mul, div_mul_cancel₀ _ hμ0.ne'] at this
              linarith
            have ht : (weighted_set_profile U (indexed_profile_mass n U A C) i μ : ℝ) = (indexed_profile_mass n U A C i j : ℝ) * μ := by
              rw [weighted_set_profile_of_mem pairwise_disjoint_1 _ _ hj, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
            have h_loc_1015 : (weighted_set_profile U (indexed_profile_mass n U A C) i μ : ℝ) ≤ (A i μ : ℝ) - C i μ := by
              have := NNReal.coe_le_coe.2 (h_le_5982 i μ)
              rwa [NNReal.coe_sub hCA] at this
            have hq := local_number_field_valuation_condition_1.sum_sq_errors_le_two (u := ((N'.card : ℝ))⁻¹) (τ := (A i μ : ℝ) - C i μ)
              (t := (weighted_set_profile U (indexed_profile_mass n U A C) i μ : ℝ)) (μ := μ) (B := mem_top_of_mem_bot) (P := p) (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))) (NNReal.coe_nonneg _) h_loc_1015 (by rw [ht]; exact h_loc_432) prime_measure_eq_3.le h_le_523 hμp.le
              hμ0.le (by have := hBA i μ; have := NNReal.coe_nonneg (C i μ); push_cast at *; linarith)
            have c2 : ((A - C) i μ : ℝ) = (A i μ : ℝ) - C i μ := NNReal.coe_sub hCA
            rw [c2, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hu1, NNReal.coe_one,
              NNReal.coe_inv, NNReal.coe_natCast]
            calc _ = ((weighted_set_profile U (indexed_profile_mass n U A C) i μ : ℝ) - ((N'.card : ℝ))⁻¹ * weighted_set_profile U (indexed_profile_mass n U A C) i μ -
                  ((A i μ : ℝ) - C i μ)) ^ 2 + (((N'.card : ℝ))⁻¹ * weighted_set_profile U (indexed_profile_mass n U A C) i μ) ^ 2 := by ring
              _ ≤ _ := hq
              _ = _ := by ring
          · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, mul_zero, zero_add]
            norm_num
            positivity
      _ = _ := by
          rw [integral_add def_100.integrable_comp_measurable par_102.integrable_comp_measurable, integral_const_mul, integral_const, smul_eq_mul]
          ring
  have hG : 0 ≤ sum_100 p n (A - C) (A - C) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun μ => by positivity
  have hsq : dist (projective_residue_weight S n (fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * weighted_set_profile U (indexed_profile_mass n U A C) m μ)
      (fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * weighted_set_profile U (indexed_profile_mass n U A C) m μ) E₁ E₂ s)
      (projective_residue_weight S n A C E₁ E₂ s) ^ 2 ≤ 2 * ((N'.card : ℝ))⁻¹ ^ 2 * sum_100 p n (A - C) (A - C) + δ ^ 2 := by
    rw [hd]
    unfold subspace_comparison sum_100
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ i ∈ Finset.range n, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
          pri_101 p (com_125.mat_100 p ((A - C) i)) (com_125.mat_100 p ((A - C) i)) +
          δ' * (2 * (p : ℝ) * mem_top_of_mem_bot + (p : ℝ) ^ 2) * (rea_101 p).real Set.univ) :=
          Finset.sum_le_sum fun i hi => exists_ad_nilpotent_eigenvector_of_row_pairings i (Finset.mem_range.1 hi)
      _ = 2 * ((N'.card : ℝ))⁻¹ ^ 2 * ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p ((A - C) i)) (com_125.mat_100 p ((A - C) i)) +
          n * (δ' * (2 * (p : ℝ) * mem_top_of_mem_bot + (p : ℝ) ^ 2) * (rea_101 p).real Set.univ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := by
          have h0 : 0 ≤ (n : ℝ) * (2 * (p : ℝ) * mem_top_of_mem_bot + (p : ℝ) ^ 2) * (rea_101 p).real Set.univ := by positivity
          nlinarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * sum_100 p n (A - C) (A - C))
  have matrix_comparison_of_local_data : 0 ≤ ((N'.card : ℝ))⁻¹ := by positivity
  have h_loc_24386 : 0 ≤ ((N'.card : ℝ))⁻¹ * √(2 * sum_100 p n (A - C) (A - C)) + δ := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg h_loc_24386 two_ne_zero).1 (hsq.trans ?_)
  have e : (((N'.card : ℝ))⁻¹ * √(2 * sum_100 p n (A - C) (A - C)) + δ) ^ 2 =
      ((N'.card : ℝ))⁻¹ ^ 2 * √(2 * sum_100 p n (A - C) (A - C)) ^ 2 +
        2 * (((N'.card : ℝ))⁻¹ * √(2 * sum_100 p n (A - C) (A - C))) * δ + δ ^ 2 := by ring
  rw [e, hs]
  nlinarith [mul_nonneg (mul_nonneg matrix_comparison_of_local_data (Real.sqrt_nonneg (2 * sum_100 p n (A - C) (A - C)))) hδ.le]

theorem residue_pair_combination_comparison (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : nonnegative_function_family_bound n A)
    (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, nonnegative_function_family_bound n (combine_residue_coordinates_with_add_hom j)) (h_loc_7048 : ∀ j, nonnegative_function_family_bound n (relation_idempotent_presentation j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ)
    (h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, C m μ < A m μ → relation_idempotent_presentation j m μ + ρ j m μ ≤ combine_residue_coordinates_with_add_hom j m μ)
    (h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, ρ j m μ ≤ t ∧ t ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), local_family_condition p δ' (combined_weight_family p n A C ρ) U →
      ∀ B : FilteredNilpotentGenerators, -paired_integrals_eq_diagonal p n A - paired_integrals_eq_diagonal p n C - δ ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) (modular_event_scalar S n N' U A C E₁ E₂) := by
  refine ⟨1, one_pos, fun δ' prime_measure_eq_3 _ ι _ U hU B => ?_⟩
  obtain ⟨hpos, hUI, hγ⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  have hφ := disjoint_partition_estimate hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have outside_exceptional_primes : ∀ (a c : ℕ → ℝ → ℝ≥0), nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → ∀ w : OnePoint (ZMod p),
      -(paired_integrals_eq_diagonal p n a + paired_integrals_eq_diagonal p n c) ≤ matrix_family_bilinear_form (projective_residue_weight S n a c E₁ E₂ w) (B.exi_106 W) := by
    intro a c ha hc w
    rw [com_125.Cone.FixedPairDecomposition.homogeneous_pair_evaluation]
    have := homogeneous_form_bound S (com_125.Cone.FixedPairDecomposition.nonnegative_family_bound_pair ha hc) (com_125.Cone.FixedPairDecomposition.uniformization_residue hE w) B
    simpa [Fin.sum_univ_two] using this
  have h_loc_8839 : ∀ V : Set ℝ, MeasurableSet V → ∀ b : ℝ≥0, (∀ μ, recursive_weight_bound V μ ≤ b) → ∀ m, m < n →
      -(paired_integrals_eq_diagonal p n (pri_103 (m + 1) (recursive_weight_bound V)) + paired_integrals_eq_diagonal p n (pri_103 m (recursive_weight_bound V))) ≤
        matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) (theta_scalar_extension S n N' V m E₁ E₂) := by
    intro V hV b hb m hm
    have hgm : Measurable (recursive_weight_bound V) := Measurable.indicator measurable_real_toNNReal hV
    have ha : nonnegative_function_family_bound n (pri_103 (m + 1) (recursive_weight_bound V)) := local_number_field_valuation_condition_1.projection_bound_of_measurable (by omega) hgm hb
    have hc : nonnegative_function_family_bound n (pri_103 m (recursive_weight_bound V)) := local_number_field_valuation_condition_1.projection_bound_of_measurable (by omega) hgm hb
    have hk : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
    unfold theta_scalar_extension
    rw [matrix_family_bilinear_form_smul_right]
    have hg := sum_bilinear_le_extension N' (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound V)) (pri_103 m (recursive_weight_bound V)) E₁ E₂ v) (B.exi_106 W)
    have hs := Finset.sum_le_sum fun w (_ : w ∈ N') => outside_exceptional_primes _ _ ha hc w
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hinv : (((N'.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N'.card : ℝ)⁻¹ := by push_cast; rfl
    rw [hinv, le_inv_mul_iff₀ hk]
    linarith
  unfold modular_event_scalar theta_residue_extension
  set γ := indexed_profile_mass n U A C with h_arg_3359
  set φ := combine_profiles n U A C with h_loc_3056
  choose lo hle_130 h_le_2395 using hU.2.2.2.1
  have hgb : ∀ i, ∀ μ, recursive_weight_bound (U i) μ ≤ ((1 + δ') * lo i).toNNReal := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_le_2395 i hμ).2
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
  have h_loc_18941 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      (paired_integrals_eq_diagonal p n (pri_103 (q.1 + 1) (recursive_weight_bound (U q.2))) + paired_integrals_eq_diagonal p n (pri_103 q.1 (recursive_weight_bound (U q.2)))) +
      (paired_integrals_eq_diagonal p n φ + paired_integrals_eq_diagonal p n φ) ≤ paired_integrals_eq_diagonal p n A + paired_integrals_eq_diagonal p n C := by
    have h_loc_18484 : ∀ i, com_125.mat_100 p (recursive_weight_bound (U i)) = recursive_weight_bound (U i) := by
      intro i
      funext μ
      by_cases hμ : μ ∈ U i
      · simp [com_125.mat_100, Set.indicator_of_mem (hUI i hμ)]
      · by_cases h2 : μ ∈ ima_100 p <;> simp [com_125.mat_100, h2, recursive_weight_bound, Set.indicator_of_notMem hμ]
    have h_loc_20465 : ∀ k, k ≤ n → ∀ x : ℝ, ∑ j ∈ Finset.range n, (if j < k then x else 0) = k * x := by
      intro k hk x
      rw [← Finset.sum_filter, show (Finset.range n).filter (· < k) = Finset.range k by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega]
      simp
    have h_loc_3675 : ∀ i, measurable_bounded_on_fundamental_interval p (recursive_weight_bound (U i)) := fun i =>
      ⟨Measurable.indicator measurable_real_toNNReal (hU.1 i), ⟨_, by rintro _ ⟨x, -, rfl⟩; exact hgb i x⟩⟩
    obtain ⟨mem_top_of_mem_bot, hBA⟩ := hA.2.1
    have h_le_2088 : ∀ m μ, weighted_set_profile U γ m μ ≤ A m μ := fun m μ =>
      (weighted_profile_le_sub (n := n) hU.2.1 hpos m μ).trans tsub_le_self
    have h_loc_1935 : ∀ m, measurable_bounded_on_fundamental_interval p (weighted_set_profile U γ m) := fun m =>
      ⟨measurable_weighted_set_profile hU.1 γ m, ⟨mem_top_of_mem_bot, by rintro _ ⟨x, -, rfl⟩; exact (h_le_2088 m x).trans (hBA m x)⟩⟩
    have constraint_indicator_product : ∀ i k, k ≤ n → paired_integrals_eq_diagonal p n (pri_103 k (recursive_weight_bound (U i))) = k * prime_profile_value p (recursive_weight_bound (U i)) := by
      intro i k hk
      unfold paired_integrals_eq_diagonal
      rw [← h_loc_20465 k hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold pri_103
      split_ifs
      · rw [h_loc_18484 i]
      · simp [com_125.mat_100, prime_profile_value]
    have binary_cubic_value_1 : ∀ m, prime_profile_value p (weighted_set_profile U γ m) = ∑ i, (γ m i : ℝ) * prime_profile_value p (recursive_weight_bound (U i)) := by
      intro m
      unfold prime_profile_value weighted_set_profile
      push_cast
      rw [integral_finsetSum _ fun i _ => (section_lifting_of_interpolation (h_loc_3675 i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have joint_observable_filtration : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        (paired_integrals_eq_diagonal p n (pri_103 (q.1 + 1) (recursive_weight_bound (U q.2))) + paired_integrals_eq_diagonal p n (pri_103 q.1 (recursive_weight_bound (U q.2)))) =
        ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * prime_profile_value p (weighted_set_profile U γ m) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [binary_cubic_value_1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [constraint_indicator_product i (m + 1) (by omega), constraint_indicator_product i m (by omega)]
      push_cast
      ring
    have dedekind_weierstrass_of_integrality : ∀ j, prime_profile_value p (com_125.mat_100 p (C j)) = prime_profile_value p (com_125.mat_100 p (φ j)) +
        ∑ m ∈ (Finset.range n).filter (j < ·), prime_profile_value p (weighted_set_profile U γ m) := by
      intro j
      have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, (com_125.mat_100 p (C j) μ : ℝ) =
          com_125.mat_100 p (φ j) μ + ∑ m ∈ (Finset.range n).filter (j < ·), (weighted_set_profile U γ m μ : ℝ) := by
        intro μ
        by_cases hμ : μ ∈ ima_100 p
        · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
          rw [← piecewise_profile_of_indexed_mass (n := n) hU.2.1 hpos hU.2.2.1 hAC j μ]
          simp only [piecewise_weighted_profile, NNReal.coe_add, NNReal.coe_sum]
          rfl
        · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
          simp [com_125.mat_100, Set.indicator_of_notMem hμ, weighted_profile_zero_outside _ _ hμ']
      unfold prime_profile_value
      simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
      rw [integral_add (section_lifting_of_interpolation (local_number_field_valuation_condition_1.measurable_bounded_of_family_bound hφ j))
          (integrable_finsetSum _ fun m _ => section_lifting_of_interpolation (h_loc_1935 m)),
        integral_finsetSum _ fun m _ => section_lifting_of_interpolation (h_loc_1935 m)]
    have analytic_polynomial_hypothesis_1 : ∀ j, prime_profile_value p (com_125.mat_100 p (C j)) + prime_profile_value p (weighted_set_profile U γ j) ≤ prime_profile_value p (com_125.mat_100 p (A j)) := by
      intro j
      unfold prime_profile_value
      rw [← integral_add (section_lifting_of_interpolation (local_number_field_valuation_condition_1.measurable_bounded_of_family_bound hC j)) (section_lifting_of_interpolation (h_loc_1935 j))]
      refine integral_mono ((section_lifting_of_interpolation (local_number_field_valuation_condition_1.measurable_bounded_of_family_bound hC j)).add (section_lifting_of_interpolation (h_loc_1935 j)))
        (section_lifting_of_interpolation (local_number_field_valuation_condition_1.measurable_bounded_of_family_bound hA j)) fun μ => ?_
      by_cases hμ : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
        have h1 := weighted_profile_le_sub (n := n) (A := A) (C := C) hU.2.1 hpos j μ
        have h2 := (hAC j μ hμ).1
        have h3 : C j μ + weighted_set_profile U γ j μ ≤ A j μ :=
          calc C j μ + weighted_set_profile U γ j μ ≤ C j μ + (A j μ - C j μ) := add_le_add_right h1 _
            _ = A j μ := add_tsub_cancel_of_le h2
        exact_mod_cast h3
      · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
        simp [com_125.mat_100, Set.indicator_of_notMem hμ, weighted_profile_zero_outside _ _ hμ']
    have analytic_mv_polynomial_condition_2 : ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), prime_profile_value p (weighted_set_profile U γ m) =
        ∑ m ∈ Finset.range n, (m : ℝ) * prime_profile_value p (weighted_set_profile U γ m) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m hm => h_loc_20465 m (Finset.mem_range.1 hm).le _
    have h_measurable_34 : paired_integrals_eq_diagonal p n φ = paired_integrals_eq_diagonal p n C - ∑ m ∈ Finset.range n, (m : ℝ) * prime_profile_value p (weighted_set_profile U γ m) := by
      unfold paired_integrals_eq_diagonal
      rw [← analytic_mv_polynomial_condition_2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [dedekind_weierstrass_of_integrality j]; ring
    have h_measurable_7 : paired_integrals_eq_diagonal p n C + ∑ m ∈ Finset.range n, prime_profile_value p (weighted_set_profile U γ m) ≤ paired_integrals_eq_diagonal p n A := by
      unfold paired_integrals_eq_diagonal
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => analytic_polynomial_hypothesis_1 j
    have hsplit : ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * prime_profile_value p (weighted_set_profile U γ m) =
        2 * ∑ m ∈ Finset.range n, (m : ℝ) * prime_profile_value p (weighted_set_profile U γ m) +
          ∑ m ∈ Finset.range n, prime_profile_value p (weighted_set_profile U γ m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [joint_observable_filtration, hsplit, h_measurable_34]
    linarith
  have h1 := pairing_box_add_of_opposite (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W))
    (prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) fun q : ℕ × ι => γ q.1 q.2 • theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂)
    (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))))
  have h2 := sum_bilinear_form_le (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) (Finset.range n ×ˢ Finset.univ)
    fun q : ℕ × ι => γ q.1 q.2 • theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂
  simp only [matrix_family_bilinear_form_smul_right] at h2
  rw [TranscendentalParameter.bilinear_form_eq_of_frame] at h1
  have h3 := outside_exceptional_primes φ φ hφ hφ ((0 : ZMod p) : OnePoint (ZMod p))
  rw [matrix_family_pairing_comm] at h3
  have h4 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      -(paired_integrals_eq_diagonal p n (pri_103 (q.1 + 1) (recursive_weight_bound (U q.2))) + paired_integrals_eq_diagonal p n (pri_103 q.1 (recursive_weight_bound (U q.2)))) ≤
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂) :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (h_loc_8839 (U q.2) (hU.1 q.2) _ (hgb q.2) q.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1)) (NNReal.coe_nonneg _)
  simp only [mul_neg, Finset.sum_neg_distrib] at h4
  linarith

end com_125.Cone.PrimeIntegrals_2
