import P.TendstoOfFlatValuationTransfer_M36406

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace TensorDensityOperator

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FiniteFieldFamily L}

theorem exists_dual_tangent_expansion {g : F → ℝ} (h : is_real_valuation g) {e : Ω} {z u : F} (k : ℤ) (m : Ω →₀ ℤ) (he : e ≠ 0) (hz : z ≠ 0)
    (hm : ∀ ξ ∈ m.support, z - algebraMap Ω F ξ ≠ 0) (hu : u ≠ 0) :
    g (e • (z ^ k * m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) * u)) =
      g (algebraMap Ω F e) + k * g z + ∑ ξ ∈ m.support, m ξ * g (z - algebraMap Ω F ξ) + g u := by
  have h1 : ∀ ξ ∈ m.support, (z - algebraMap Ω F ξ) ^ m ξ ≠ 0 := fun ξ hξ => zpow_ne_zero _ (hm ξ hξ)
  have h2 : m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) ≠ 0 := Finset.prod_ne_zero_iff.2 h1
  have h3 := mul_ne_zero (zpow_ne_zero k hz) h2
  rw [Algebra.smul_def, h _ _ ((map_ne_zero _).2 he) (mul_ne_zero h3 hu), h _ _ h3 hu, h _ _ (zpow_ne_zero k hz) h2,
    h.adjoin_zpow_and_map hz, Finsupp.prod, h.witt_filtration_finset_prod _ _ h1, Finset.sum_congr rfl fun ξ hξ => h.adjoin_zpow_and_map (hm ξ hξ) (m ξ)]
  ring

theorem transfer {R : Type} [CommRing R] (M : AnalyticLocalSection Ω F S) (β : S.monodromy_comparison_condition) (m : Ω →₀ ℤ) (o : Place_1 Ω F → ℤ)
    (g : Place_1 Ω F → R) (g' : Ω → R) (hm : ∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ)
    (ho : ∀ x, M.Over x β → o x = m (x.val (M.par β)))
    (hg : ∀ x, M.Over x β → o x ≠ 0 → g x = g' (x.val (M.par β))) :
    ∑ᶠ (x) (_ : M.Over x β), (o x : R) * g x = ∑ ξ ∈ m.support, (m ξ : R) * g' ξ := by
  choose pt exists_ad_nilpotent_eigenvector_of_row_pairings huniq using hm
  rw [finsum_cond_eq_sum_of_cond_iff (fun x => (o x : R) * g x) (p := fun x => M.Over x β)
    (t := m.support.attach.image fun ξ => pt ξ.1 ξ.2), Finset.sum_image,
    ← Finset.sum_attach m.support]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    obtain ⟨h1, h2⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings ξ.1 ξ.2
    have h3 := ho _ h1
    rw [h2] at h3
    rw [hg _ h1 (h3 ▸ Finsupp.mem_support_iff.1 ξ.2), h2, h3]
  · intro ξ _ coordinate_values _ h
    exact Subtype.ext ((exists_ad_nilpotent_eigenvector_of_row_pairings ξ.1 ξ.2).2.symm.trans ((congrArg (fun x => Place_1.val x (M.par β)) h).trans
      (exists_ad_nilpotent_eigenvector_of_row_pairings coordinate_values.1 coordinate_values.2).2))
  · intro x hx
    constructor
    · intro h
      have h0 : x.val (M.par β) ∈ m.support := by
        rw [Finsupp.mem_support_iff, ← ho x h]
        rintro h0
        simp [h0] at hx
      exact Finset.mem_image.2 ⟨⟨_, h0⟩, Finset.mem_attach _ _, (huniq _ h0 x ⟨h, rfl⟩).symm⟩
    · intro h
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 h
      exact (exists_ad_nilpotent_eigenvector_of_row_pairings ξ.1 ξ.2).1

variable [IsCurveFunctionField Ω F] {t : Ω}

theorem valuation_estimate_of_local_coordinates (k : NormalLevelSubgroup) (ht : TrivialPolynomialReduction L t) (X : Frame Ω F) {b : AbsoluteValueExtensionPoint L t} {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M)
    (β : S.monodromy_comparison_condition) {f : F} (hf : f ≠ 0) : ∃ (ε : ℝ) (j : ℤ) (m : Ω →₀ ℤ), (β ∉ S.filtration_data_of_injective_cast → j = 0) ∧
      (∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧
      (∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le f = m (x.val (M.par β))) ∧ eta_100 (M.v β.1 f) = ε ∧
      (M.height_estimate_of_quartic_duplication Ω β f : ℝ) = j + ∑ ξ ∈ m.support, (m ξ : ℝ) ∧
      (β ∈ S.filtration_data_of_injective_cast → eta_100 (M.v (S.adj_100 β).1 f) = ε + j * M.sum_nat_abs_coeff_le β + ∑ ξ ∈ m.support, m ξ * eta_100 (b.1 ξ) ∧
        (M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) f : ℝ) = -j) ∧
      ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le f = 0 → eta_100 (b.1 (x.val f)) =
        ε + j * eta_100 (b.1 (x.val (M.par β))) + ∑ ξ ∈ m.support, m ξ * eta_100 (b.1 (x.val (M.par β) - ξ)) := by
  have hC := k.has_100
  have hV := k.normal_level_of_local_section ht hM
  obtain ⟨e, j, m, u, he, hj, hm, hu, rfl, ho⟩ := k.loc.factor L Ω F t ht X b S M hM β f hf
  obtain ⟨-, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := k.loc.coord L Ω F t ht X b S M hM β
  obtain ⟨d1, d2, -⟩ := k.loc.clear L Ω F t ht X b S M hM β
  have hz : M.par β ≠ 0 := fun h => by simp [h] at curve_point_vanishing_of_fiber_hypotheses
  have hξ : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by
    have := (d1 ξ (hm ξ hξ)).1
    simp [h] at this
  have hu1 := hu.2 β (by simp)
  have exists_bounded_automorphy_factor_1 : is_real_valuation fun a => (M.height_estimate_of_quartic_duplication Ω β a : ℝ) := fun a a' ha ha' => by simp [hV.translate_arithmetic_action β a a' ha ha']
  have s1 : ∀ a, M.v β.1 a = 1 → M.height_estimate_of_quartic_duplication Ω β a = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 a) := fun a ha => by
    simpa using hV.eq_dehomogenization_of_homogeneous_iff β a 1 (by simpa using ha)
  have e1 := exists_dual_tangent_expansion exists_bounded_automorphy_factor_1 j m he hz hξ hu.local_factor_congruence
  simp only [hV.even_height_inequalities_zero β e he, s1 _ curve_point_vanishing_of_fiber_hypotheses, (hM.par β).2.1, s1 _ hu1.1,
    β.2.order_eq_zero_of_congr_one hC hu1.2] at e1
  rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ)) fun ξ hξ => by
    rw [s1 _ (d1 ξ (hm ξ hξ)).1, (d1 ξ (hm ξ hξ)).2.1, (hM.par β).2.1]; simp] at e1
  refine ⟨eta_100 (b.1 e), j, m, hj, fun ξ hξ => c2 ξ (hm ξ hξ), ho, ?_, by simpa using e1, fun hβ => ⟨?_, ?_⟩, ?_⟩
  · have := exists_dual_tangent_expansion (is_real_valuation_of_nnreal (M.v β.1)) j m he hz hξ hu.local_factor_congruence
    rw [Finset.sum_eq_zero fun ξ hξ => by rw [(d1 ξ (hm ξ hξ)).1, multiplier_one, mul_zero]] at this
    simpa [hM.ext, curve_point_vanishing_of_fiber_hypotheses, hu1.1, multiplier_one] using this
  · have := exists_dual_tangent_expansion (is_real_valuation_of_nnreal (M.v (S.adj_100 β).1)) j m he hz hξ hu.local_factor_congruence
    rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ) * eta_100 (b.1 ξ)) fun ξ hξ => by
      rw [(d1 ξ (hm ξ hξ)).2.2 hβ]] at this
    simpa [hM.ext, hu.valuation_eq_one_of_one, multiplier_one, AnalyticLocalSection.sum_nat_abs_coeff_le] using this
  · have h1 := k.finsum_over_fiber_eq_base_add_ite ht hM β hf
    have h2 := transfer (R := ℤ) M β m _ (fun _ => 1) (fun _ => 1) (fun ξ hξ => c2 ξ (hm ξ hξ)) ho fun _ _ _ => rfl
    simp only [Int.cast_id, mul_one] at h2
    rw [h2, if_pos hβ] at h1
    have h3 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h3 e1
    linarith
  · intro x hx h0
    have hp : x.finrank_le_sum_local_contributions 0 (M.par β) := (hM.par β).1.1 x hx
    rw [← lead_of_exponent_zero b.1 h0, exists_dual_tangent_expansion (lead_is_real_valuation hC b.1 x) j m he hz hξ hu.local_factor_congruence,
      lead_of_exponent_zero b.1 (hC.field_algebra_condition Ω F x e he), x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31,
      lead_of_exponent_zero b.1 (hu.1 x hx).1, x_loc_7.valuation_eq_one_of_sub_one_lt_one_3 b.1 (hu.1 x hx).2, multiplier_one, add_zero]
    congr 1
    · congr 1
      by_cases hβ : β ∈ S.filtration_data_of_injective_cast
      · rw [lead_of_exponent_zero b.1 (d2 hβ x hx)]
      · simp [hj hβ]
    · refine Finset.sum_congr rfl fun ξ h => ?_
      have wed_100 : x.val (M.par β - algebraMap Ω F ξ) = x.val (M.par β) - ξ := by
        rw [x.val_sub_1 hC hp (x.constant_regular_at_place hC.field_algebra_condition ξ), x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
      have eva_108 : x.val (M.par β) - ξ ≠ 0 := fun h' => Finsupp.mem_support_iff.1 h (by
        rw [← sub_eq_zero.1 h', ← ho x hx, h0])
      rw [lead_of_exponent_zero b.1 ((x.value_ne_zero_iff_order_eq_zero hC (hξ ξ h)
        (x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hp (x.constant_regular_at_place hC.field_algebra_condition ξ))).1 (wed_100 ▸ eva_108)), wed_100]

end TensorDensityOperator

theorem matrix_extension_bound : intermediate_valuation_separation := by
  intro k L Ω F _ _ _ _ _ _ t ht X b S M hM β f f' hf hf' hd
  obtain ⟨ε, j, m, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := TensorDensityOperator.valuation_estimate_of_local_coordinates k ht X hM β hf
  obtain ⟨ε', j', m', evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data⟩ := TensorDensityOperator.valuation_estimate_of_local_coordinates k ht X hM β hf'
  have hs : ∑ ξ ∈ m.support, (m ξ : ℝ) * ∑ coordinate_values ∈ m'.support, m' coordinate_values * eta_100 (b.1 (ξ - coordinate_values)) =
      ∑ coordinate_values ∈ m'.support, (m' coordinate_values : ℝ) * ∑ ξ ∈ m.support, m ξ * eta_100 (b.1 (coordinate_values - ξ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun coordinate_values _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [b.1.map_sub_swap]
    ring
  unfold log_derivative_identity
  rw [TensorDensityOperator.transfer M β m _ _ (fun ξ => ε' + j' * eta_100 (b.1 ξ) + ∑ coordinate_values ∈ m'.support, m' coordinate_values * eta_100 (b.1 (ξ - coordinate_values))) a2 a3
      fun x hx h => ideal_polynomial_data x hx ((hd x hx).resolve_left h),
    TensorDensityOperator.transfer M β m' _ _ (fun ξ => ε + j * eta_100 (b.1 ξ) + ∑ coordinate_values ∈ m.support, m coordinate_values * eta_100 (b.1 (ξ - coordinate_values))) blm_100 def_100
      fun x hx h => a7 x hx ((hd x hx).resolve_right h), le_one_sub_inv_mul, par_102, iterate_two_pow_le_ack, auxiliary_height_bound]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ (j : ℝ), mul_left_comm _ (j' : ℝ),
    ← Finset.mul_sum, hs]
  by_cases hβ : β ∈ S.filtration_data_of_injective_cast
  · rw [if_pos hβ, if_pos hβ, (iterate_ack_le_higher_ack hβ).1, (iterate_ack_le_higher_ack hβ).2, (polynomial_matrix_data_1 hβ).1, (polynomial_matrix_data_1 hβ).2]
    ring
  · rw [if_neg hβ, if_neg hβ, a1 hβ, evr_100 hβ]
    push_cast
    ring

end w_arith.ValuedFieldExtensions_5.Inter
