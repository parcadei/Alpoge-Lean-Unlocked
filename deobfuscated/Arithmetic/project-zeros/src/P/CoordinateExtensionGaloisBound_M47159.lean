module
public import P.PolynomialListSizeBounds_M65761
public import P.SubmoduleLeOfPrimeScale_M71765
public import P.GaloisPowerSeriesBound_M56326
public import P.GaloisIndexStepSpec_M77663
public import P.EncodingBoundsOfSmallRange_M23469
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasureBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_extension_galois_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → PolynomialListBounds L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.PolynomialListSizeBounds f n m F Λ → f a τ i ≠ 0 →
      SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
      E.arithmetic_measure_constant * ∑ j ∈ Finset.range (f a τ i), E.polynomial_list_profile (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i)) (E.measure_index i) j -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f a τ i))) q X)
          (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) F X)) := by
  classical
  intro k
  obtain ⟨k', c₁, h₁⟩ := submodule_le_of_prime_scale hH k
  obtain ⟨c₂, h₂⟩ := galois_power_series_bound hH k'
  refine ⟨max (max c₁ c₂) 1, fun E hE ι _ _ f n m F Λ q _ X a τ i hI period_pairing_add_left_1 h_loc_5708 h_loc_23479 h_loc_1951 hX => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_lt_564 : i + E.m₁ < E.preserves_product_and_polynomial := hI.support_add_lt a τ i period_pairing_add_left_1
  have h_loc_21171 : i < E.preserves_product_and_polynomial := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 h_loc_21171⟩
  have hV : E.galois_index_step (τ, i) ∈ E.configuration_weight_sum := by
    unfold configuration_weight_sum
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, combine_polynomial_list_bounds f τ' j ≠ 0 → j + E.m₁ < E.preserves_product_and_polynomial := by
    intro τ' j h
    unfold combine_polynomial_list_bounds at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.support_add_lt b τ' j hb
  have h_le_7061 : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) 1 := le_self_pow₀ map_zeta_ratio (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have h_loc_6107 : f a τ i ≤ combine_polynomial_list_bounds f τ i :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
  have h_inj_66 : f a τ i ≤ F := by
    calc f a τ i ≤ combine_polynomial_list_bounds f τ i := h_loc_6107
      _ ≤ E.conjugate_index_1 (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i)) := by
          unfold conjugate_index_1
          have par_101 : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.galois_index_step x = E.galois_index_step (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => combine_polynomial_list_bounds f x.1 x.2)
            (fun _ _ => Nat.zero_le _) par_101
      _ ≤ F := hI.flat_sum_le _
  have h_loc_10182 : 1 ≤ m := le_trans hI.one_le_parameter hI.n_le_m
  obtain ⟨hpo, hnum⟩ := E.galois_index_step_spec (τ, i) h_loc_21171
  set d := f a τ i with hd
  set V := E.galois_index_step (τ, i) with h_arg_13208
  let v : PrimeSumParameters_1 L := fun τ' j k => if τ' = τ ∧ j = i ∧ k < d then 1 else 0
  have h_loc_1352 : E.frame_vanishing_and_independence v = E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i d) := by
    funext τ' k μ
    unfold frame_vanishing_and_independence exists_multiple_of_eigenvalue_mem galois_polynomial_bounds
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : τ' = τ <;> by_cases h2 : j = i <;> by_cases h3 : k < d <;> simp [v, h1, h2, h3]
  have projection_intertwines_matrix : ∀ τ' j, galois_polynomial_bounds τ i d τ' j ≤ m := by
    intro τ' j
    unfold galois_polynomial_bounds
    split_ifs
    · exact le_trans (hI.depth_le a τ i) hI.n_le_m
    · exact Nat.zero_le _
  have hpc : ∀ τ' j, galois_polynomial_bounds τ i d τ' j ≤ combine_polynomial_list_bounds f τ' j := by
    intro τ' j
    unfold galois_polynomial_bounds
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact h_loc_6107
    · exact Nat.zero_le _
  have h_loc_15316 : E.EncodingSizeBounds m (E.frame_vanishing_and_independence v) q := by
    rw [h_loc_1352]; exact E.encoding_bounds_of_small_range _ projection_intertwines_matrix h_loc_10182 hI.nat_abs_le_level_bound hI.m_le_z h_loc_5708
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_loc_17884 : (F : ℝ) ≤ E.Z ^ 3 := by
    have : (F : ℝ) ≤ m := by exact_mod_cast hI.degree_le_size
    calc (F : ℝ) ≤ E.Z := this.trans hI.m_le_z
      _ ≤ E.Z ^ 3 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have h_mem_1440 : E.galois_weight_bound_1 m F (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence v) :=
    h₂ E h_loc_11752 m F v (galois_polynomial_bounds τ i d) h_loc_10182 hI.m_le_z hI.nat_abs_le_level_bound h_loc_17884 projection_intertwines_matrix h_loc_15316.2.2.2.1
      (fun τ' j μ => le_of_eq (congrFun (congrFun (congrFun h_loc_1352 τ') j) μ)) (fun V' => (E.conjugate_mono hpc V').trans (hI.flat_sum_le V'))
  obtain ⟨hanti, -⟩ := E.conjugate_bounds_nonneg (combine_polynomial_list_bounds f) hV
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z :=
    Real.coe_toNNReal _ (mul_nonneg E.g.beta_condition.le (le_trans (by norm_num) map_zeta_ratio))
  have h_iff_5 : ∀ j, E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V j ≤ E.g.β * E.Z := fun j =>
    (E.combined_conjugate_bound_le hI hV j).trans (hA ▸ hI.scaled_quotient_le)
  have h_le_6533 : ∀ j, F ≤ j → E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V j = 0 := fun j hj =>
    E.conjugate_sequence_eq_zero (combine_polynomial_list_bounds f) hV ((hI.flat_sum_le V).trans hj)
  have h_inj_122 : E.galois_polynomial_bound (combine_polynomial_list_bounds f) V (E.measure_index i) ≠ 0 := by
    unfold galois_polynomial_bound
    rw [if_pos hnum, hpo]
    exact Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero period_pairing_add_left_1) h_loc_6107)
  obtain ⟨h_le_7214, hα0, h_arg_1954⟩ := E.galois_polynomial_nonzero_criterion (combine_polynomial_list_bounds f) hf h_le_7061 hV hnum h_inj_122
  rw [hpo] at h_arg_1954
  have hc := h₁ E h_loc_9427 m m F q (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V) (E.polynomial_list_profile (combine_polynomial_list_bounds f) V (E.measure_index i)) τ i v X h_loc_10182
    le_rfl hI.degree_le_size hI.m_le_z hI.nat_abs_le_level_bound h_loc_21171 hanti h_iff_5 h_le_6533
    (fun j hj => hα0 j ((hI.flat_sum_le V).trans hj)) h_le_7214 h_arg_1954 h_loc_15316 h_mem_1440 (E.relative_differential_of_arithmetic h_loc_23479) h_loc_1951 hX
  have hsum : ∑ j ∈ Finset.range F, E.polynomial_list_profile (combine_polynomial_list_bounds f) V (E.measure_index i) j * (v τ i j : ℝ) =
      ∑ j ∈ Finset.range d, E.polynomial_list_profile (combine_polynomial_list_bounds f) V (E.measure_index i) j := by
    rw [← Finset.sum_range_add_sum_Ico _ h_inj_66]
    have e1 : ∑ j ∈ Finset.range d, E.polynomial_list_profile (combine_polynomial_list_bounds f) V (E.measure_index i) j * (v τ i j : ℝ) =
        ∑ j ∈ Finset.range d, E.polynomial_list_profile (combine_polynomial_list_bounds f) V (E.measure_index i) j :=
      Finset.sum_congr rfl fun j hj => by simp [v, Finset.mem_range.1 hj]
    have e2 : ∑ j ∈ Finset.Ico d F, E.polynomial_list_profile (combine_polynomial_list_bounds f) V (E.measure_index i) j * (v τ i j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [v, not_lt.2 (Finset.mem_Ico.1 hj).1]
    rw [e1, e2, add_zero]
  rw [hsum, h_loc_1352] at hc
  exact hc

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasureBounds

end
