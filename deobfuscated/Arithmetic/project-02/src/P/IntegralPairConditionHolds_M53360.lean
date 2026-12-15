import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace is_unramified_extension_1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}

theorem valuation_eq_one_of_unit (hC : Bou_101) (hM : LocalSectionSlopeCondition b M) {γ : S.monodromy_comparison_condition}
    (hR : ∀ f, f ∈ comparison_valuation_ring M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.finrank_le_sum_local_contributions 0 (M.red γ.1 f)) {u : F} (h0 : u ≠ 0)
    (hu : u ∈ comparison_valuation_ring M γ) (hu' : u⁻¹ ∈ comparison_valuation_ring M γ) :
    M.v γ.1 u = 1 ∧ γ.2.valuation_pow_degree_le_of_total_degree_le (M.red γ.1 u) = 0 := by
  obtain ⟨h1, h_loc_21736⟩ := (hR u).1 hu
  obtain ⟨h2, h2'⟩ := (hR _).1 hu'
  have wed_100 : M.v γ.1 u = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : ℝ≥0) = M.v γ.1 (u * u⁻¹) := by rw [mul_inv_cancel₀ h0, map_one]
      _ = M.v γ.1 u * M.v γ.1 u⁻¹ := map_mul _ _ _
      _ ≤ M.v γ.1 u * 1 := by gcongr
      _ = M.v γ.1 u := mul_one _
  have hr : M.red γ.1 u ≠ 0 := (hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero h1).mp wed_100
  refine ⟨wed_100, ?_⟩
  rw [hM.toCompatibleValuationReductions.red_inv_of_valuation_one wed_100] at h2'
  have a1 := (γ.2.filtration_iff_le_valuation hr).mp h_loc_21736
  have a2 := (γ.2.filtration_iff_le_valuation (inv_ne_zero hr)).mp h2'
  rw [γ.2.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hr] at a2
  omega

theorem comparison_valuation_eq (hC : Bou_101) (hM : LocalSectionSlopeCondition b M) {γ : S.monodromy_comparison_condition}
    (hR : ∀ f, f ∈ comparison_valuation_ring M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.finrank_le_sum_local_contributions 0 (M.red γ.1 f)) {q g : F} {k : ℕ} (hq : q ≠ 0)
    (hg : g ≠ 0) (com_102 : (comparison_valuation_ring M γ).valuation q = (comparison_valuation_ring M γ).valuation (g * M.par γ ^ k)) :
    M.v γ.1 (q / g) = 1 ∧ γ.2.valuation_pow_degree_le_of_total_degree_le (M.red γ.1 (q / g)) = k := by
  obtain ⟨h_loc_4461, hpo, -⟩ := hM.par γ
  have hpr : M.red γ.1 (M.par γ) ≠ 0 := by
    intro h
    rw [h, Place_1.valuation_eq_exp_neg_order] at hpo
    exact zero_ne_one hpo
  have h_loc_17970 : M.v γ.1 (M.par γ) = 1 := (hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero h_loc_4461.2.1).mpr hpr
  have hp0 : M.par γ ≠ 0 := by
    rintro h
    rw [h, map_zero] at h_loc_17970
    exact zero_ne_one h_loc_17970
  have hgp : g * M.par γ ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hp0)
  have hu : q / (g * M.par γ ^ k) ∈ comparison_valuation_ring M γ := (valuation_aeval_le_pow _ hgp).mp com_102.le
  have hu' : (q / (g * M.par γ ^ k))⁻¹ ∈ comparison_valuation_ring M γ := by
    rw [inv_div]
    exact (valuation_aeval_le_pow _ hq).mp com_102.ge
  obtain ⟨huv, huo⟩ := valuation_eq_one_of_unit hC hM hR (div_ne_zero hq hgp) hu hu'
  have e : q / g = M.par γ ^ k * (q / (g * M.par γ ^ k)) := by
    field_simp
  have hpk : M.v γ.1 (M.par γ ^ k) = 1 := by rw [map_pow, h_loc_17970, one_pow]
  rw [e, map_mul, hpk, huv, mul_one]
  refine ⟨rfl, ?_⟩
  rw [hM.toCompatibleValuationReductions.reduce_prime_pow_mul γ.1 _ _ hpk.le huv.le, hM.toCompatibleValuationReductions.reduction_pow h_loc_4461.2.1,
    hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ (pow_ne_zero _ hpr) ((hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero huv.le).mp huv),
    γ.2.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 hpr, hpo, huo]
  ring

end is_unramified_extension_1

open is_unramified_extension_1 in
theorem integral_pair_condition_holds : integral_pair_condition := by
  intro hK hLK L Ω F _ _ _ _ _ _ t hB X b S M hM P hP n k q G _ tan_101 hG
  have hC := hK.has_100
  have h_le_663 := hLK.rings L Ω F t hB X b S M hM
  set D : CartierDivisor Ω F := hol_100 Ω q + n • X.K with hD
  have lie_102 : ∀ β ∈ P, ∑ᶠ (y) (_ : M.Over y β), y.valuation_pow_degree_le_of_total_degree_le (q / G β) = 2 * k := by
    intro β hβ
    have h_mem_1324 : S.adj_100 β ∈ P ∨ S.adj_100 (S.adj_100 β) ∈ P := Or.inr (by rwa [S.pointwise_refl_eq_1])
    obtain ⟨hne_106, h_loc_18737, -, com_102⟩ := hG β (Or.inl hβ)
    obtain ⟨h_loc_20583, h_arg_8701, -, h_loc_15598⟩ := hG (S.adj_100 β) h_mem_1324
    obtain ⟨hv1, h_le_1058⟩ := comparison_valuation_eq hC hM (h_le_663.2 β).1 tan_101 hne_106 com_102
    obtain ⟨polynomial_span_condition_holds, h_loc_17390⟩ := comparison_valuation_eq hC hM (h_le_663.2 (S.adj_100 β)).1 tan_101 h_loc_20583 h_loc_15598
    have hw : G (S.adj_100 β) / G β ∈ comparison_valuation_ring M (S.adj_100 β) :=
      ((h_le_663.2 (S.adj_100 β)).2.2.2 _ (by rw [M.atlas_invariant_under_adjoint]; exact h_loc_18737)).1
    have hw' : (G (S.adj_100 β) / G β)⁻¹ ∈ comparison_valuation_ring M (S.adj_100 β) := by
      rw [inv_div]
      have := h_arg_8701
      rw [S.pointwise_refl_eq_1] at this
      exact ((h_le_663.2 (S.adj_100 β)).2.2.2 _ this).1
    obtain ⟨hwv, hwo⟩ := valuation_eq_one_of_unit hC hM (h_le_663.2 (S.adj_100 β)).1 (div_ne_zero h_loc_20583 hne_106) hw hw'
    have e : q / G β = q / G (S.adj_100 β) * (G (S.adj_100 β) / G β) := by
      field_simp
    have h_le_6051 : M.v (S.adj_100 β).1 (q / G β) = 1 := by rw [e, map_mul, polynomial_span_condition_holds, hwv, mul_one]
    have exists_bounded_automorphy_factor_1 := hM.slope β (q / G β) 1 1 (by rw [one_smul]; exact hv1) (by rw [one_smul]; exact h_le_6051)
    rw [one_smul, h_le_1058] at exists_bounded_automorphy_factor_1
    simp only [hP hβ, ↓reduceIte] at exists_bounded_automorphy_factor_1
    unfold AnalyticLocalSection.Over at exists_bounded_automorphy_factor_1 ⊢
    rw [exists_bounded_automorphy_factor_1, e, hM.toCompatibleValuationReductions.reduce_prime_pow_mul _ _ _ polynomial_span_condition_holds.le hwv.le,
      hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ ((hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero polynomial_span_condition_holds.le).mp polynomial_span_condition_holds) ((hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero hwv.le).mp hwv),
      h_loc_17390, hwo]
    ring
  have key : ∀ β ∈ P, ∑ y ∈ D.support, (if M.Over y β then D y else 0) = 2 * k := by
    intro β hβ
    obtain ⟨hne_106, -, h_loc_11950, -⟩ := hG β (Or.inl hβ)
    rw [← finsum_eq_sum_of_support_subset (fun y => if M.Over y β then D y else 0) ?_, ← lie_102 β hβ]
    · refine finsum_congr fun y => ?_
      rw [finsum_eq_if]
      split_ifs with h
      · rw [hD, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, holomorphic_order_eq_valuation_exponent hC.algebraic_relation tan_101,
          y.ord_div hC.intermediate_field_polynomial_condition_holds_6 tan_101 hne_106, h_loc_11950 y h]
        ring
      · rfl
    · intro y hy
      rw [Function.mem_support] at hy
      split_ifs at hy
      · exact Finsupp.mem_support_iff.mpr hy
      · exact absurd rfl hy
  unfold sum_eq_zero_of_moments_eq_zero
  rw [← hD, Finsupp.sum]
  calc ∑ y ∈ D.support, (D y : ℝ) * ∑ β ∈ P with M.Over y β, M.sum_nat_abs_coeff_le β / 2
      = ∑ β ∈ P, M.sum_nat_abs_coeff_le β / 2 * ((∑ y ∈ D.support, (if M.Over y β then D y else 0) : ℤ) : ℝ) := by
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = ∑ β ∈ P, M.sum_nat_abs_coeff_le β / 2 * ((2 * k : ℤ) : ℝ) := Finset.sum_congr rfl fun β hβ => by rw [key β hβ]
    _ ≤ k * ∑ β ∈ P, M.sum_nat_abs_coeff_le β := by
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun β _ => ?_)
        push_cast
        ring

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
