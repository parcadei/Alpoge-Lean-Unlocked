module

public import P.PolynomialListSizeBounds_M65761
public import P.GaloisFieldMeasureCondition_M09036
public import P.UniformBoundOfGaloisMeasure_M29141
public import P.GaloisIndexStepSpec_M77663
public import P.CoordinateExtensionGaloisBound_M47159
public import P.CoordinateExtensionUniformBound_M68880

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_error_le_inv_double (E : BlowupSequenceOpenCover L) (k : ℕ) : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_lt_1098 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h3 : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_comm (3 : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (inv_nonneg.2 h_lt_1098.le) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have hβ : 0 ≤ E.g.β := E.g.beta_condition.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ]

theorem coordinate_extension_estimate_1 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → PolynomialListBounds L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.PolynomialListSizeBounds f n m F Λ → f a τ i ≠ 0 →
      SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
      E.arithmetic_measure_constant * ∑ j ∈ Finset.range (f a τ i), E.polynomial_list_profile (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i)) (E.measure_index i) j -
          (Real.sqrt E.N₁)⁻¹ * isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f a τ i))) q X) *
            isi_100 (E.scaled_coordinate_measure (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) F X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f a τ i))) q X)
          (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F)) q X)) := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := AdelicMeasureBounds.coordinate_extension_galois_bound hH (k + 2)
  obtain ⟨c₂, h₂⟩ := uniform_bound_of_galois_measure hH (k + 2)
  obtain ⟨c₃, h₃⟩ := AdelicMeasureBounds.coordinate_extension_uniform_bound hH (k + 2)
  refine ⟨max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ f n m F Λ q _ X a τ i hI period_pairing_add_left_1 h_loc_5708 h_loc_23479 h_loc_1951 hX => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc1 : 1 ≤ max (max c₁ c₂) (max c₃ 1) := le_trans (le_max_right _ _) (le_max_right _ _)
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
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) (max c₃ 1) := le_self_pow₀ map_zeta_ratio (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have h_inj_66 : f a τ i ≤ F := by
    calc f a τ i ≤ combine_polynomial_list_bounds f τ i := Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
      _ ≤ E.conjugate_index_1 (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i)) := by
          unfold conjugate_index_1
          have par_101 : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.galois_index_step x = E.galois_index_step (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => combine_polynomial_list_bounds f x.1 x.2)
            (fun _ _ => Nat.zero_le _) par_101
      _ ≤ F := hI.flat_sum_le _
  have hm1 : 1 ≤ m := hI.one_le_parameter.trans hI.n_le_m
  have e₁ := h₁ E h_loc_9427 f n m F Λ q X a τ i hI period_pairing_add_left_1 h_loc_5708 h_loc_23479 h_loc_1951 hX
  have e₂ := h₂ E h_loc_11752 m F q (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) τ i (f a τ i) X hm1 hI.degree_le_size
    hI.m_le_z hI.nat_abs_le_level_bound (E.conjugate_bounds_nonneg (combine_polynomial_list_bounds f) hV).1
    (fun j => (E.combined_conjugate_bound_le hI hV j).trans hI.scaled_quotient_le)
    (fun j hj => E.conjugate_sequence_eq_zero (combine_polynomial_list_bounds f) hV ((hI.flat_sum_le _).trans hj))
    (fun j _ => (E.conjugate_bound_zero_or_ge (combine_polynomial_list_bounds f) hf h_le_7061 hV j).1)
    (fun j => (E.conjugate_bound_zero_or_ge (combine_polynomial_list_bounds f) hf h_le_7061 hV j).2) h_lt_564 h_inj_66 h_loc_5708 h_loc_23479 h_loc_1951 hX
  have e₃ := h₃ E h_loc_13482 f n m F Λ q X a τ i hI period_pairing_add_left_1 h_loc_5708 h_loc_23479 h_loc_1951 hX
  have e₄ := sqrt_error_le_inv_double E k
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
