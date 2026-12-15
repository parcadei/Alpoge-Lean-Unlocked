module
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem valuation_exponent_div (P : PadicComplexValuation k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (f / g) = P.valuation_pow_degree_le_of_total_degree_le f - P.valuation_pow_degree_le_of_total_degree_le g := by
  have hinv := P.valuation_exponent_zpow_1 g (-1)
  rw [zpow_neg_one] at hinv
  rw [div_eq_mul_inv, P.valuation_exponent_mul hf (inv_ne_zero hg)]
  linarith

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem finrank_map_mul_left {s : F} (hs : s ≠ 0) (V : Submodule k F) :
    Module.finrank k (V.map (LinearMap.mulLeft k s)) = Module.finrank k V :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k s) (mul_right_injective₀ hs) V).finrank_eq.symm

private theorem residual_zero_of_monic_division {A B : Isr_100 k F} {f : F} (hAB : A ≤ B + exists_monic_division_degree_bound k f)
    (hB : lie_residual_commutes B = 0) : lie_residual_commutes A = 0 := by
  have hle : lie_residual_commutes A ≤ lie_residual_commutes (B + exists_monic_division_degree_bound k f) := Submodule.finrank_mono (theta_translate_mono hAB)
  rw [lie_residual_add_relative (principal_divisor_mem_submodule f)] at hle
  omega

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem map_divisor_space_mul_left {D D' : Isr_100 k F} {s s' : F} (hs : s ∈ galois_double_theta_translate D')
    (hs' : s' ∈ galois_double_theta_translate D') (hs0 : s ≠ 0) (h_ne_zero_1215 : s' ≠ 0)
    (hme_109 : ∀ P : PadicComplexValuation k F, P.valuation_pow_degree_le_of_total_degree_le s = -D' P ∨ P.valuation_pow_degree_le_of_total_degree_le s' = -D' P) :
    (galois_double_theta_translate D).map (LinearMap.mulLeft k s) ⊓ (galois_double_theta_translate D).map (LinearMap.mulLeft k s') =
      (galois_double_theta_translate (D - D')).map (LinearMap.mulLeft k (s * s')) := by
  apply le_antisymm
  · rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    simp only [LinearMap.mulLeft_apply] at hab ⊢
    refine ⟨a / s', ?_, by simp only [LinearMap.mulLeft_apply]; field_simp⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
      rintro rfl
      simp [hs0, ha0] at hab
    have hba : a / s' = b / s := by
      rw [div_eq_div_iff h_ne_zero_1215 hs0]
      linear_combination -hab
    show a / s' ∈ galois_double_theta_translate (D - D')
    rw [mem_divisor_space_iff_2 (div_ne_zero ha0 h_ne_zero_1215)]
    intro P
    rcases hme_109 P with h | h
    · rw [hba, valuation_exponent_div P analytic_polynomial_condition_of_special_linear hs0, h, Finsupp.sub_apply]
      have := (mem_divisor_space_iff_2 analytic_polynomial_condition_of_special_linear).1 hb P
      linarith
    · rw [valuation_exponent_div P ha0 h_ne_zero_1215, h, Finsupp.sub_apply]
      have := (mem_divisor_space_iff_2 ha0).1 ha P
      linarith
  · rintro x ⟨c, hc, rfl⟩
    have hD : D' + (D - D') = D := add_sub_cancel D' D
    refine ⟨⟨s' * c, hD ▸ mul_mem_divisor_space_add hs' hc, ?_⟩, ⟨s * c, hD ▸ mul_mem_divisor_space_add hs hc, ?_⟩⟩ <;>
      simp only [LinearMap.mulLeft_apply] <;> ring

theorem pair_of_prescribed_orders {W D D' : Isr_100 k F} (hW : LevelIndexedCoordinateFamily W) {s s' : F} (hs : s ∈ galois_double_theta_translate D') (hs' : s' ∈ galois_double_theta_translate D')
    (hs0 : s ≠ 0) (h_ne_zero_1215 : s' ≠ 0) (hme_109 : ∀ P : PadicComplexValuation k F, P.valuation_pow_degree_le_of_total_degree_le s = -D' P ∨ P.valuation_pow_degree_le_of_total_degree_le s' = -D' P)
    (h_mem_816 : lie_residual_commutes (W - D + D') = 0) :
    galois_double_theta_translate (D + D') = (galois_double_theta_translate D).map (LinearMap.mulLeft k s) ⊔ (galois_double_theta_translate D).map (LinearMap.mulLeft k s') := by
  have hE : 0 ≤ exists_monic_division_degree_bound k s + D' := (mem_divisor_space_iff_1 hs0).1 hs
  have h_loc_7224 : lie_residual_commutes (W - D) = 0 := residual_zero_of_monic_division (f := s) (B := W - D + D') (by
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) h_mem_816
  have h_loc_1225 : lie_residual_commutes (W - (D + D')) = 0 := residual_zero_of_monic_division (f := s * s) (B := W - D + D') (by
    rw [deriv_mul_eventually hs0 hs0]
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) h_mem_816
  have r1 := hW (D + D')
  have r2 := hW D
  have add_le_mul_add_div := hW (D - D')
  rw [show W - (D - D') = W - D + D' by abel, h_mem_816] at add_le_mul_add_div
  rw [h_loc_1225] at r1
  rw [h_loc_7224] at r2
  rw [map_add] at r1
  rw [map_sub] at add_le_mul_add_div
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq ((galois_double_theta_translate D).map (LinearMap.mulLeft k s))
    ((galois_double_theta_translate D).map (LinearMap.mulLeft k s'))
  rw [map_divisor_space_mul_left hs hs' hs0 h_ne_zero_1215 hme_109, finrank_map_mul_left (mul_ne_zero hs0 h_ne_zero_1215),
    finrank_map_mul_left hs0, finrank_map_mul_left h_ne_zero_1215] at hinf
  have hle : (galois_double_theta_translate D).map (LinearMap.mulLeft k s) ⊔ (galois_double_theta_translate D).map (LinearMap.mulLeft k s') ≤
      galois_double_theta_translate (D + D') := by
    refine sup_le (Submodule.map_le_iff_le_comap.2 fun a ha => ?_)
      (Submodule.map_le_iff_le_comap.2 fun a ha => ?_) <;>
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, add_comm]
      exact mul_mem_divisor_space_add (by assumption) ha
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  change _ = lie_residual_commutes (D + D')
  change _ + lie_residual_commutes (D - D') = lie_residual_commutes D + lie_residual_commutes D at hinf
  omega
end IntermediateFieldArithmetic
