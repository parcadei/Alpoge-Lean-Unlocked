module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

namespace w_arith.Deduction_1.BinaryValues_1

open MvPolynomial

namespace PolynomialSpecialization_17

theorem swap_variables_eval (z : ℚ × ℚ) : energy_gap_le_perturbed_norm_sq (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) z = z.swap := by
  simp [energy_gap_le_perturbed_norm_sq, ev, renameEquiv_apply, Prod.swap]

theorem small (h_mem_2328 : polynomial_value_growth_1) (hG : DifferentialCoordinateSystem) (hCS : polynomial_value_density) (h_mem_2040 : polynomial_values_density_condition) (h_mem_130 : polynomial_value_cover)
    (hSE : polynomial_values_growth_condition) (hQF : polynomial_values_pairing_condition) {f : BinaryPolynomial_1} {lam μ : ℚ} {a : ℝ} (htop : NonvanishingThetaIndex f lam μ)
    (homogeneous_pred : 0 < lam) (h_le_5226 : lam ≤ 1) (ha : 0 < a) (hk : 1 ≤ encard_ge_of_short_vector f lam μ a)
    (hirr : lam = 1 → Irrational a) (hnum : ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r)) :
    uniform_number_field_property_2 (rational_approximation_region lam a) (binary_value_condition_1 f) ∨ complex_realization_condition f ∨ (binary_polynomial_condition f ∧ encard_ge_of_short_vector f lam μ a = 1) := by
  rcases h_mem_2328 f lam μ a htop homogeneous_pred h_le_5226 ha hk hnum with
    h | ⟨rfl, rfl, h2⟩ | ⟨rfl, hμ, exists_weighted_homogeneous_monic_relation⟩ | ⟨rfl, hμ, valuation_condition_of_analytic_hypotheses, exists_weighted_homogeneous_monic_relation⟩ | ⟨rfl, h1, ht⟩
  · exact Or.inl (hG f lam μ a htop homogeneous_pred h_le_5226 ha hk h)
  · exact Or.inl (hCS f a htop ha h2)
  · have hi := hirr rfl
    generalize hm : encard_ge_of_short_vector f 1 μ a = k at *
    subst hμ
    exact Or.inl (h_mem_2040 f k a htop ha hi exists_weighted_homogeneous_monic_relation hk hm)
  · have hi := hirr rfl
    generalize hm : encard_ge_of_short_vector f 1 μ a = k at *
    subst hμ
    rcases h_mem_130 f k a htop exists_weighted_homogeneous_monic_relation valuation_condition_of_analytic_hypotheses hm with h | ⟨b, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hSE f k a b hi exists_weighted_homogeneous_monic_relation valuation_condition_of_analytic_hypotheses hb)
  · exact Or.inr (Or.inr ⟨hQF f lam htop homogeneous_pred ht, h1⟩)

theorem not_rational_power_reciprocal {lam : ℚ} {a : ℝ} (homogeneous_pred : 0 < lam) (ha : 0 < a)
    (hden : ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r)) :
    ¬ ((1 / lam).num = 1 ∧ ∃ r : ℚ, (a ^ (-(1 / lam : ℝ))) ^ (1 / lam).den = r) := by
  rintro ⟨h1, r, hr⟩
  have hpos : 0 < lam.num := Rat.num_pos.2 homogeneous_pred
  have hd : lam.den = 1 := by
    rw [one_div, Rat.num_inv, Int.sign_eq_one_of_pos hpos, one_mul] at h1
    exact_mod_cast h1
  have hcast : ((1 / lam).den : ℝ) = lam := by
    simp only [one_div, Rat.den_inv, hpos.ne', ↓reduceIte]
    rw [Rat.cast_def, hd, Nat.cast_one, div_one, Nat.cast_natAbs, Int.cast_abs,
      abs_of_pos (by exact_mod_cast hpos)]
  have h_loc_22361 : (lam : ℝ) ≠ 0 := by exact_mod_cast homogeneous_pred.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, hcast,
    show -(1 / (lam : ℝ)) * lam = -1 by field_simp, Real.rpow_neg_one] at hr
  exact hden ⟨hd, r⁻¹, by rw [Rat.cast_inv, ← hr, inv_inv]⟩

theorem binary_value_reciprocal_swap (special_linear : homogeneous_polynomial_values_condition) (hT : matrix_family_continuity_condition) (hST : reciprocal_exponent_swap_condition) {f : BinaryPolynomial_1} {lam : ℚ} {a : ℝ}
    {P : Prop} (homogeneous_pred : 0 < lam) (ha : 0 < a)
    (h : uniform_number_field_property_2 (rational_approximation_region (1 / lam) (a ^ (-(1 / lam : ℝ)))) (binary_value_condition_1 (rename (Equiv.swap 0 1) f)) ∨
      complex_realization_condition (rename (Equiv.swap 0 1) f) ∨ (binary_polynomial_condition (rename (Equiv.swap 0 1) f) ∧ P)) :
    uniform_number_field_property_2 (rational_approximation_region lam a) (binary_value_condition_1 f) ∨ complex_realization_condition f ∨ (binary_polynomial_condition f ∧ P) := by
  have h_loc_23633 : renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) f = rename (Equiv.swap 0 1) f :=
    renameEquiv_apply _ _ _
  have h0 : energy_gap_le_perturbed_norm_sq (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) 0 = 0 := by
    rw [swap_variables_eval]; rfl
  rcases h with ⟨κ, c, hκ, hc, hS⟩ | h | ⟨h, hP⟩
  · obtain ⟨infinite_place_bounds_1, c₀, h_ne_zero_697, hc₀, hsub⟩ := hST lam a κ c homogeneous_pred ha hκ
    refine Or.inl ⟨infinite_place_bounds_1, c₀, h_ne_zero_697, hc₀, ?_⟩
    have hsurj : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, energy_gap_le_perturbed_norm_sq (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1))
        ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) :=
      fun z => ⟨z.swap, by rw [swap_variables_eval]; rfl⟩
    have commuting_matrix_polynomial_relation := (hT _ f (rational_approximation_region (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c) h0).2.2.2.2.2.2 hsurj
      (by rwa [h_loc_23633])
    refine (special_linear f).1 (rational_approximation_region lam a infinite_place_bounds_1 c₀) _ ?_ commuting_matrix_polynomial_relation
    intro z hz
    exact ⟨z.swap, hsub hz, by rw [swap_variables_eval, Prod.swap_swap]⟩
  · exact Or.inr (Or.inl ((hT _ f Set.univ h0).2.2.2.1 (by rwa [h_loc_23633])))
  · exact Or.inr (Or.inr ⟨(hT _ f Set.univ h0).2.2.2.2.1 (by rwa [h_loc_23633]), hP⟩)

end PolynomialSpecialization_17

theorem polynomial_value_lower_bound_holds : polynomial_value_lower_bound := by
  intro special_linear hT hSM hST h_mem_2328 hG hCS h_mem_2040 h_mem_130 hSE hQF f lam μ a htop homogeneous_pred ha hk hden hnum
  rcases le_or_gt lam 1 with hle | hgt
  · refine PolynomialSpecialization_17.small h_mem_2328 hG hCS h_mem_2040 h_mem_130 hSE hQF htop homogeneous_pred hle ha hk ?_ hnum
    rintro rfl ⟨r, rfl⟩
    exact hden ⟨Rat.den_one, r, rfl⟩
  · obtain ⟨h_mem_1482, hm⟩ := hSM f lam μ a htop homogeneous_pred ha
    have hlt : 1 / lam < 1 := by rw [div_lt_one homogeneous_pred]; exact hgt
    refine PolynomialSpecialization_17.binary_value_reciprocal_swap special_linear hT hST homogeneous_pred ha ?_
    rw [← hm]
    refine PolynomialSpecialization_17.small h_mem_2328 hG hCS h_mem_2040 h_mem_130 hSE hQF h_mem_1482 (by positivity) hlt.le
      (Real.rpow_pos_of_pos ha _) (hm ▸ hk) (fun h => absurd h hlt.ne)
      (PolynomialSpecialization_17.not_rational_power_reciprocal homogeneous_pred ha hden)

end w_arith.Deduction_1.BinaryValues_1
