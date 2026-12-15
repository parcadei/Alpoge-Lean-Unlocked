import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : FiniteFieldFamily L} {V : ResidueValuationFamily F S} {β : S.monodromy_comparison_condition} {x : F}

private def co (x : F) (e c : Ω) : F := (x - algebraMap Ω F e) / algebraMap Ω F c

private theorem coefficient_eq_mul_exp (e a a' : Ω) : scaled_ball_mean_le_integral x e (e + a' - a) = co x e (a' - a) := by
  have : e + a' - a - e = a' - a := by ring
  rw [scaled_ball_mean_le_integral, this, co]

private theorem co_sub (e e' c : Ω) : co x e c - algebraMap Ω F ((e' - e) / c) = co x e' c := by
  simp only [co, map_div₀, map_sub]
  ring

private theorem completion_coordinate_smul (e c : Ω) : co x e c = c⁻¹ • (x - algebraMap Ω F e) := by
  rw [co, Algebra.smul_def, map_inv₀, div_eq_inv_mul]

private theorem valuation_normalized_coordinate (hV : CompatibleValuationReductions b V) (i : S.ι) (e c : Ω) :
    V.v i (co x e c) = V.v i (x - algebraMap Ω F e) / b c := by rw [co, map_div₀, hV.ext]

private theorem size {w : Valuation F ℝ≥0} {a c : Ω} (hc : 0 < b c) (h : IntegralValuationPresentation b w (co x a c)) (e : Ω) :
    w (x - algebraMap Ω F e) = max (b c) (b (e - a)) := by
  have h1 := (h ((e - a) / c)).2
  rw [co_sub, co, map_div₀, (h c).1, div_eq_iff hc.ne', max_mul, one_mul, map_div₀, div_mul_cancel₀ _ hc.ne'] at h1
  exact h1

private theorem even_height_decomposition (hC : Bou_101) (hb : AlgebraicallyClosedValuedExtension L b) (hV : CompatibleValuationReductions b V) {e c : Ω} (hc : 0 < b c)
    (h : V.padic_matrix_polynomial_condition β (co x e c)) (e' : Ω) : V.padic_matrix_polynomial_condition β (co x e' c) ↔ b (e' - e) < b c := by
  rw [← div_lt_one₀ hc, ← map_div₀, ← padic_condition_iff_valuation_lt_one (β := β) hC hb hV, ← co_sub e e']
  exact ⟨fun h2 => by simpa using padic_polynomial_condition_sub hC hV h h2, fun h2 => padic_polynomial_condition_sub hC hV h h2⟩

private theorem coordinate_condition_of_lt (hV : CompatibleValuationReductions b V) {e c : Ω} (h : V.v β.1 (x - algebraMap Ω F e) < b c) :
    V.padic_matrix_polynomial_condition β (co x e c) :=
  padic_polynomial_condition_of_small hV (by rw [valuation_normalized_coordinate hV]; exact (div_lt_one₀ (zero_le.trans_lt h)).2 h)

private theorem shifted_height_ne_zero (hV : CompatibleValuationReductions b V) (k : V.NormalLevelSubgroup b) {e c : Ω} (hc : 0 < b c) (h : V.padic_matrix_polynomial_condition β (co x e c))
    (h1 : V.v β.1 (x - algebraMap Ω F e) = b c) : V.height_estimate_of_quartic_duplication Ω β (x - algebraMap Ω F e) ≠ 0 := by
  have h2 : V.v β.1 (co x e c) = 1 := by rw [valuation_normalized_coordinate hV, h1, div_self hc.ne']
  have h3 := (β.2.filtration_iff_le_valuation ((hV.valuation_eq_one_iff_red_ne_zero h2.le).1 h2)).1 h.2
  rw [completion_coordinate_smul] at h2 h3
  rw [k.eq_dehomogenization_of_homogeneous_iff β _ _ h2]
  omega

private theorem inverse_coordinate_change_estimate (hC : Bou_101) (hb : AlgebraicallyClosedValuedExtension L b) (hV : CompatibleValuationReductions b V) {a e c c' : Ω} (hc : 0 < b c)
    (hx : x - algebraMap Ω F a ≠ 0) (h : V.padic_matrix_polynomial_condition β (co x a c)⁻¹) (he : b (e - a) ≤ b c) (hc' : b c' = b c)
    (hr : V.v β.1 (co x e c') ≤ 1 ∧ V.EquivariantDomainMap (co x e c') β) : False := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hc1 : c' ≠ 0 := by rintro rfl; simp [← hc'] at hc
  have h1 := equivariant_domain_closed_under_addition hC hV (domain_mul hC hV hr (integral_constant_compatibility (c := c' / c) hC hb hV (by simp [hc', hc.ne'])))
    (integral_constant_compatibility (c := (e - a) / c) hC hb hV (by rw [map_div₀]; exact (div_le_one₀ hc).2 he))
  have e1 : co x e c' * algebraMap Ω F (c' / c) + algebraMap Ω F ((e - a) / c) = co x a c := by
    have : algebraMap Ω F c' ≠ 0 := by simpa using hc1
    simp only [co, map_div₀, map_sub]
    field_simp
    ring
  rw [e1] at h1
  have h2 := padic_condition_mul hC hV h h1.1 h1.2
  rw [inv_mul_cancel₀ (show co x a c ≠ 0 from div_ne_zero hx (by simpa using hc0))] at h2
  exact not_padic_condition_one hC hb hV h2

private theorem radius_lt_center_distance (hC : Bou_101) (hb : AlgebraicallyClosedValuedExtension L b) (hV : CompatibleValuationReductions b V) {a a₂ c₂ : Ω}
    (hx : x - algebraMap Ω F a₂ ≠ 0) (h : V.padic_matrix_polynomial_condition β (co x a₂ c₂)⁻¹)
    (h1 : V.v β.1 (x - algebraMap Ω F a) < b (a₂ - a)) : b c₂ < b (a₂ - a) := by
  have h0 : 0 < b (a₂ - a) := zero_le.trans_lt h1
  have h2 := coordinate_condition_of_lt hV h1
  have h3 := equivariant_domain_closed_under_addition hC hV ⟨h2.1, equivariant_domain_map_of_padic_condition h2⟩ (integral_constant_compatibility (c := -((a₂ - a) / (a₂ - a))) hC hb hV (by simp [h0.ne']))
  rw [map_neg, ← sub_eq_add_neg, co_sub] at h3
  have h4 := padic_condition_mul hC hV h h3.1 h3.2
  have e1 : (co x a₂ c₂)⁻¹ * co x a₂ (a₂ - a) = algebraMap Ω F (c₂ / (a₂ - a)) := by
    simp only [co, map_div₀, inv_div]
    rw [div_mul_div_cancel₀ hx]
  rwa [e1, padic_condition_iff_valuation_lt_one hC hb hV, map_div₀, div_lt_one₀ h0] at h4

end

theorem valuation_reduction_condition_holds_1 : valuation_reduction_condition := by
  intro hC hG hK h_le_3895 h_loc_8922 L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have ch := h_le_3895 L Ω F b S V hb hV f hT.full
  have k := hK L Ω F b S V hb hV
  have tr := h_loc_8922 L Ω F b S V hb hV X B f hT
  simp only [coefficient_eq_mul_exp] at tr
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  choose π hπ hz using hT.vert
  have pos : ∀ ρ ∈ B.offDiag, 0 < b (ρ.2 - ρ.1) := fun ρ hρ => by
    simpa [pos_iff_ne_zero] using sub_ne_zero.2 (Finset.mem_offDiag.1 hρ).2.2.symm
  have hg : ∀ i, IntegralValuationPresentation b (V.v i) (co X.x (π i).1 ((π i).2 - (π i).1)) := fun i => by
    have := k.integral_valuation_presentation i
    rwa [hz i] at this
  have sz := fun i => size (pos _ (hπ i)) (hg i)
  have mem : ∀ i, (π i).1 ∈ B := fun i => (Finset.mem_offDiag.1 (hπ i)).1
  have pair : ∀ a ∈ B, ∀ a' ∈ B, 0 < b (a' - a) → (a, a') ∈ B.offDiag := fun a ha a' ha' h =>
    Finset.mem_offDiag.2 ⟨ha, ha', by rintro (rfl : a = a'); simp at h⟩
  have eval_zero_or_eventually_ne_zero : ∀ γ : S.monodromy_comparison_condition, ¬V.padic_matrix_polynomial_condition γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹ → ∃ e,
      b (e - (π γ.1).1) ≤ b ((π γ.1).2 - (π γ.1).1) ∧ V.padic_matrix_polynomial_condition γ (co X.x e ((π γ.1).2 - (π γ.1).1)) := fun γ h => by
    have h1 := ((hG L Ω F b hb _ _).2 (hg γ.1)).1
    have h2 := evaluation_remainder_condition hC hb hV ⟨h1.le, by_contra fun hh => h (padic_condition_inv_of_not_equivariant hC hV h1 hh)⟩
    have h0 : (π γ.1).2 - (π γ.1).1 ≠ 0 := by simpa [pos_iff_ne_zero] using pos _ (hπ γ.1)
    generalize V.ev γ _ = l at h2
    refine ⟨(π γ.1).1 + algebraMap L Ω l * ((π γ.1).2 - (π γ.1).1), ?_, ?_⟩
    · rw [add_sub_cancel_left, map_mul]
      exact mul_le_of_le_one_left zero_le (hb.pol_103 l)
    · rwa [← co_sub (π γ.1).1, add_sub_cancel_left, mul_div_cancel_right₀ _ h0]
  by_cases h1 : ∃ y, V.SubspaceDivisorData b f β y ∧ y.finrank_le_sum_local_contributions 0 X.x ∧ y.val X.x ∈ B
  · obtain ⟨y, hy, hyx, h_mem_824⟩ := h1
    refine ⟨y.val X.x, fun γ hγ => ?_, fun y' hy' hyx' h_mem_1751 => by_contra fun eva_108 => ?_⟩
    · have hy2 := (ch.saturation_of_divisor_data β γ y hy).2 hγ
      rcases le_or_gt (b (y.val X.x - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · exact shifted_height_ne_zero hV k (pos _ (hπ _)) ((tr _ (hπ _) γ).2 y _ hy2 hyx rfl h_mem_824 h) (by rw [sz, max_eq_left h])
      · have h0 := zero_le.trans_lt h
        have h2 := (tr _ (pair _ (mem _) _ h_mem_824 h0) γ).2 y _ hy2 hyx rfl h_mem_824 le_rfl
        exact absurd ((even_height_decomposition hC hb hV h0 (coordinate_condition_of_lt hV (by simpa [sz] using h)) _).1 h2) (lt_irrefl _)
    · have h0 : 0 < b (y'.val X.x - y.val X.x) := by simpa [pos_iff_ne_zero] using sub_ne_zero.2 eva_108
      have h2 := (tr _ (pair _ h_mem_824 _ h_mem_1751 h0) β).2
      exact absurd ((even_height_decomposition hC hb hV h0 (h2 y _ hy hyx rfl h_mem_824 (by simp)) _).1 (h2 y' _ hy' hyx' rfl h_mem_1751 le_rfl))
        (lt_irrefl _)
  suffices ∃ a : Ω, ∀ γ, V.ReciprocalAffineCharts Ω f β γ → V.height_estimate_of_quartic_duplication Ω γ (X.x - algebraMap Ω F a) ≠ 0 from
    this.imp fun a h => ⟨h, fun y h2 h3 h4 => absurd ⟨y, h2, h3, h4⟩ h1⟩
  by_cases h2 : ∃ g, V.ReciprocalAffineCharts Ω f β g ∧ V.padic_matrix_polynomial_condition g (co X.x (π g.1).1 ((π g.1).2 - (π g.1).1))⁻¹
  · obtain ⟨g, hg1, hg2⟩ := h2
    refine ⟨(π g.1).1, fun γ hγ => ?_⟩
    have admissible_polynomial_family_estimate := reciprocal_charts_trans (reciprocal_affine_charts_symm hγ) hg1
    have p1 := pos _ (hπ γ.1)
    by_cases h3 : V.padic_matrix_polynomial_condition γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹
    · rcases le_or_gt (b ((π g.1).1 - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · have h4 : V.v γ.1 (co X.x (π g.1).1 ((π γ.1).2 - (π γ.1).1)) = 1 := by
          rw [valuation_normalized_coordinate hV, sz, max_eq_left h, div_self p1.ne']
        intro h5
        refine inverse_coordinate_change_estimate hC hb hV p1 (hx _) h3 h rfl ⟨h4.le, Or.inr ?_⟩
        rw [completion_coordinate_smul] at h4 ⊢
        rw [← k.eq_dehomogenization_of_homogeneous_iff γ _ _ h4, h5]
      · have h0 := zero_le.trans_lt h
        have h4 : V.v γ.1 (X.x - algebraMap Ω F (π γ.1).1) < b ((π g.1).1 - (π γ.1).1) := by simpa [sz] using h
        have h5 := radius_lt_center_distance hC hb hV (hx _) (((tr _ (hπ g.1) g).1 γ (reciprocal_affine_charts_symm admissible_polynomial_family_estimate)).1 hg2) h4
        have abv_100 := ((tr _ (pair _ (mem _) _ (mem _) h0) γ).1 g admissible_polynomial_family_estimate).2 _ (by simp) (coordinate_condition_of_lt hV h4)
        exact absurd ((even_height_decomposition hC hb hV h0 abv_100 _).1 (coordinate_condition_of_lt hV (by simpa [sz] using h5))) (lt_irrefl _)
    · obtain ⟨e, he, wed_100⟩ := eval_zero_or_eventually_ne_zero γ h3
      have h4 := ((tr _ (hπ γ.1) γ).1 g admissible_polynomial_family_estimate).2 e he wed_100
      have h5 := h4.1
      rw [valuation_normalized_coordinate hV, div_le_one₀ p1, sz, max_le_iff] at h5
      have abv_100 : b ((π g.1).1 - e) < b ((π γ.1).2 - (π γ.1).1) := by
        rcases h5.1.lt_or_eq with h | h
        · exact (even_height_decomposition hC hb hV p1 h4 _).1 (coordinate_condition_of_lt hV (by simpa [sz] using h))
        · exact (inverse_coordinate_change_estimate hC hb hV (pos _ (hπ g.1)) (hx _) hg2 (h ▸ h5.2) h.symm ⟨h4.1, equivariant_domain_map_of_padic_condition h4⟩).elim
      refine shifted_height_ne_zero hV k p1 ((even_height_decomposition hC hb hV p1 wed_100 _).2 abv_100) ?_
      rw [sz, max_eq_left]
      simpa using b.map_add_le abv_100.le he
  · obtain ⟨e, he, wed_100⟩ := eval_zero_or_eventually_ne_zero β fun h => h2 ⟨β, reciprocal_charts_of_equivariant_map V hβ, h⟩
    refine ⟨e, fun γ hγ => ?_⟩
    obtain ⟨e', lie_bracket_eq_zero_of_ne, hv'⟩ := eval_zero_or_eventually_ne_zero γ fun h => h2 ⟨γ, hγ, h⟩
    have h3 := ((tr _ (hπ β.1) β).1 γ hγ).2 e he wed_100
    have h4 := (((tr _ (hπ γ.1) γ).1 β (reciprocal_affine_charts_symm hγ)).2 e' lie_bracket_eq_zero_of_ne hv').1
    have h5 := h3.1
    rw [valuation_normalized_coordinate hV, div_le_one₀ (pos _ (hπ _))] at h4 h5
    refine shifted_height_ne_zero hV k (pos _ (hπ _)) h3 (le_antisymm h5 ?_)
    rw [sz] at h4 ⊢
    exact ((le_max_left _ _).trans h4).trans (le_max_left _ _)

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
