import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valued_intermediate_field_restriction_holds

theorem coordinate_dichotomy_eq_of_same_class {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : IterateUpperBound L t}
    {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') : b.exists_adjoin_coeffs_of_valuation_cover N = b'.exists_adjoin_coeffs_of_valuation_cover N := by
  unfold AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

end valued_intermediate_field_restriction_holds

theorem valued_intermediate_field_restriction_holds : valued_intermediate_field_restriction := by
  intro hB L Ω _ _ _ t ht φ hφ hpos
  have hM := hB.2.mean L Ω t ht
  have hC := hB.1
  obtain ⟨⟨N, hN⟩, h_loc_3500⟩ := hφ
  obtain ⟨h_loc_11649, π, hπ, h_loc_13418, h_loc_11950, h_loc_21451, -⟩ := hM.exists_finsupp_finite_place_exponents N
  have := h_loc_11649
  obtain ⟨s, hs⟩ := hM.finite N _ h_loc_3500
  let h_loc_18120 : Place_1 L N.1 → ℝ := fun P => φ (hπ P).choose / (hπ P).choose.exists_adjoin_coeffs_of_valuation_cover N
  have h_loc_4232 : ∀ b, h_loc_18120 (π b) * b.exists_adjoin_coeffs_of_valuation_cover N = φ b := by
    intro b
    have h_loc_19963 : AbsoluteValueExtensionPoint.SamePowerClasses N (hπ (π b)).choose b := (h_loc_13418 _ _).1 (hπ (π b)).choose_spec
    have hu := (hM.eventually_norm_sub_fderiv_le_second_variable N b).1
    show φ (hπ (π b)).choose / (hπ (π b)).choose.exists_adjoin_coeffs_of_valuation_cover N * b.exists_adjoin_coeffs_of_valuation_cover N = φ b
    rw [hN _ _ h_loc_19963, valued_intermediate_field_restriction_holds.coordinate_dichotomy_eq_of_same_class h_loc_19963]
    exact div_mul_cancel₀ _ hu.ne'
  have hsupp : ∀ P, h_loc_18120 P ≠ 0 → P ∈ s.image π := by
    intro P hP
    obtain ⟨b, rfl⟩ := hπ P
    have hb : φ b ≠ 0 := by
      intro h0
      apply hP
      have h1 := h_loc_4232 b
      rw [h0] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hM.eventually_norm_sub_fderiv_le_second_variable N b).1.ne'
    rcases hs b with h | ⟨b', hb', h_loc_19963⟩
    · exact absurd h hb
    · exact Finset.mem_image.2 ⟨b', hb', ((h_loc_13418 b b').2 h_loc_19963).symm⟩
  let ψ : Place_1 L N.1 →₀ ℝ := Finsupp.onFinset (s.image π) h_loc_18120 hsupp
  have hψ : ∀ P, ψ P = h_loc_18120 P := fun P => Finsupp.onFinset_apply
  have h_loc_13238 : φ = fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := by
    funext b
    rw [hψ, h_loc_4232]
  have hsum : 0 < ψ.sum (fun _ x => x) := by
    rw [h_loc_13238, (h_loc_21451 ψ).2] at hpos
    have h0 : (0 : ℝ) < finrank L⟮t⟯ N.1 := by
      have := N.2
      exact_mod_cast Module.finrank_pos
    exact (div_pos_iff_of_pos_right h0).1 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((2 * prime_matrix_condition_of_siegel_geometry L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x))
  have form_nonneg_of_mem : 0 < n := by
    have h0 :
        (0 : ℝ) ≤ ((2 * prime_matrix_condition_of_siegel_geometry L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x) :=
      div_nonneg (Nat.cast_nonneg _) hsum.le
    exact_mod_cast h0.trans_lt hn
  have hnS : ((2 * prime_matrix_condition_of_siegel_geometry L N.1 + ψ.support.card : ℕ) : ℝ) < n * ψ.sum (fun _ x => x) := by
    rwa [div_lt_iff₀ hsum] at hn
  let valuation_subring_tuple_condition : Place_1 L N.1 → ℤ := fun P => ⌊(n : ℝ) * ψ P⌋
  have h_loc_19097 : ∀ P, valuation_subring_tuple_condition P ≠ 0 → P ∈ ψ.support := by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    show ⌊(n : ℝ) * ψ P⌋ = 0
    rw [h0, mul_zero, Int.floor_zero]
  let E : CartierDivisor L N.1 := Finsupp.onFinset ψ.support valuation_subring_tuple_condition h_loc_19097
  have hE : ∀ P, E P = valuation_subring_tuple_condition P := fun P => Finsupp.onFinset_apply
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℤ) < E.finrank_adjoin_le_card_of_galois_labels := by
    have h1 : E.finrank_adjoin_le_card_of_galois_labels = ∑ P ∈ ψ.support, valuation_subring_tuple_condition P := by
      unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
      exact Finsupp.onFinset_sum h_loc_19097 (fun _ => rfl)
    have h2 : ψ.sum (fun _ x => x) = ∑ P ∈ ψ.support, ψ P := rfl
    have h3 : ∑ P ∈ ψ.support, ((n : ℝ) * ψ P - 1) ≤ ∑ P ∈ ψ.support, (valuation_subring_tuple_condition P : ℝ) :=
      Finset.sum_le_sum fun P _ => by
        have := Int.sub_one_lt_floor ((n : ℝ) * ψ P)
        simp only [valuation_subring_tuple_condition]
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← h2] at h3
    have h4 : (2 * (prime_matrix_condition_of_siegel_geometry L N.1 : ℝ)) < ((∑ P ∈ ψ.support, valuation_subring_tuple_condition P : ℤ) : ℝ) := by
      push_cast at hnS ⊢
      linarith
    rw [h1]
    exact_mod_cast h4
  have hrank := hC.field_algebra_condition_16 L N.1 E (by omega)
  have h_lt_1150 : 0 < Module.finrank L (galois_double_theta_translate L E) := by omega
  have := Module.nontrivial_of_finrank_pos h_lt_1150
  obtain ⟨⟨f, h_mem_99⟩, eq_zero_of_rat_mul_integral⟩ := exists_ne (0 : galois_double_theta_translate L E)
  have h_loc_6604 : f ≠ 0 := fun h => eq_zero_of_rat_mul_integral (Subtype.ext h)
  have has_independent_restrictions := (hC.algebraic_extension_condition_1 L N.1 E f).1 h_mem_99
  have := ht.closed
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((f : N.1) : Ω) form_nonneg_of_mem
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    apply h_loc_6604
    have h0 : ((f : N.1) : Ω) = 0 := by rw [← ha, zero_pow form_nonneg_of_mem.ne']
    exact_mod_cast h0
  · have hl : eta_100 (b.1 ((f : N.1) : Ω)) = (π b).valuation_pow_degree_le_of_total_degree_le f * b.exists_adjoin_coeffs_of_valuation_cover N := h_loc_11950 b f
    have hp : eta_100 (b.1 (a ^ n)) = n * eta_100 (b.1 a) := by rw [map_pow, matrix_bounds_of_pow]
    rw [ha, hl] at hp
    rcases has_independent_restrictions (π b) with h | h
    · exact absurd h h_loc_6604
    rw [hE] at h
    have hfl : (valuation_subring_tuple_condition (π b) : ℝ) ≤ n * ψ (π b) := Int.floor_le _
    have hu := (hM.eventually_norm_sub_fderiv_le_second_variable N b).1
    have h_loc_7993 : φ b = ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := by rw [hψ, h_loc_4232]
    have h' : ((-(valuation_subring_tuple_condition (π b)) : ℤ) : ℝ) ≤ ((π b).valuation_pow_degree_le_of_total_degree_le f : ℝ) := by exact_mod_cast h
    push_cast at h'
    have hn' : (0 : ℝ) < n := by exact_mod_cast form_nonneg_of_mem
    have hk : -(n : ℝ) * φ b ≤ n * eta_100 (b.1 a) := by
      rw [← hp, h_loc_7993]
      nlinarith
    nlinarith

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
