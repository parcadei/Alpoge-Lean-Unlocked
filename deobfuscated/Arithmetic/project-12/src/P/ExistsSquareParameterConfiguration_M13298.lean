import P.AlgebraicIndependentOfAdjoinEqTop_M04188

namespace w_arith.ValueGroupArithmetic
open w_arith.PolyValuations

namespace GradedFractionGenerators
variable {κ : Type} [Field κ] {G : GradedFractionGenerators κ} {t S x : κ} {k : ℕ}

theorem max_sq_eq_of_mutual_bounds (a : Γ) : max 1 (a ^ 2) = max 1 a ^ 2 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h 2), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h 2)]

theorem square_parameter_iff (hS : S ^ 2 = t) : G.H t k x ↔ G.H S (2 * k) x := by
  have e : ∀ d, max 1 (G.v d t) ^ k = max 1 (G.v d S) ^ (2 * k) := fun d => by
    rw [← hS, map_pow, max_sq_eq_of_mutual_bounds, pow_mul]
  exact ⟨fun h d => by rw [← e d]; exact h d, fun h d => by rw [e d]; exact h d⟩

theorem sqrt_not_mem_of_sq_not_mem (ht : t ∉ G.C) (hS : S ^ 2 = t) : S ∉ G.C := fun h => ht (by rw [← hS]; exact G.C.pow_mem h 2)

theorem exists_square_root_decomposition (ht : t ∉ G.C) (hS : S ^ 2 = t) {g α β : κ} (hα : G.H t 1 α) (hβ : G.H t 1 β)
    (e : g ^ 2 = t ^ 3 * α + β) :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ α = ν ^ 2 ∧ β = ν' ^ 2 ∧ g = S ^ 3 * ν + ν' :=
  split (sqrt_not_mem_of_sq_not_mem ht hS) ((square_parameter_iff hS).1 hα) ((square_parameter_iff hS).1 hβ) (by rw [e, ← hS]; ring)

theorem exists_diagonal_ad_basis (ht : t ∉ G.C) (hS : S ^ 2 = t) {q m y y' : κ} (hq : G.H t 2 q) (hm : m ∈ G.C)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : (q + m * t) ^ 4 * t = t ^ 7 * y + y') :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ q = m * t + S ^ 3 * ν + ν' := by
  have hg : G.H t 2 (q + m * t) := (hq.add ((H.block_mem_lie_algebra_iff hm).mul H.hom_200)).mono (by norm_num)
  obtain ⟨α, β, hα, hβ, -, -, e1⟩ := exists_square_decomposition_of_quartic ht hg hy hy' e
  obtain ⟨ν, ν', h1, h2, -, -, e2⟩ := exists_square_root_decomposition ht hS hα hβ e1
  exact ⟨ν, ν', h1, h2, by linear_combination e2 - m * t * G.two⟩

theorem exists_square_parameter_configuration (hS : S ^ 2 = t) {q₁ q₂ m1 dot_product_singleton_words a1 evr_100 a2 blm_100 is_compatible_embedding Y transform_point : κ} (h1 : G.H S 1 a1) (h_loc_21736 : G.H S 1 evr_100)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 blm_100) (c1 : m1 ∈ G.C) (c2 : dot_product_singleton_words ∈ G.C) (continuous_dbar_norm_sq_sum : is_compatible_embedding ∈ G.C)
    (hY : G.H t 3 Y) (hY' : G.H t 3 transform_point)
    (e1 : q₁ = m1 * S ^ 2 + S ^ 3 * a1 + evr_100) (e2 : q₂ = dot_product_singleton_words * S ^ 2 + S ^ 3 * a2 + blm_100)
    (e : t * (is_compatible_embedding * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + transform_point) :
    ∃ n1 ∈ G.C, ∃ power_growth_estimate_of_le_pow ∈ G.C, is_compatible_embedding * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + evr_100 + dot_product_singleton_words * S ^ 6 + S ^ 7 * a2 + S ^ 4 * blm_100 +
      S ^ 4 * evr_100 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + power_growth_estimate_of_le_pow := by
  have directional_valuation : G.H S 6 Y := (square_parameter_iff hS).1 hY
  have h_loc_21013 : G.H S 6 transform_point := (square_parameter_iff hS).1 hY'
  subst hS e1 e2
  obtain ⟨P, hP⟩ : ∃ P, P = is_compatible_embedding * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + evr_100 + dot_product_singleton_words * S ^ 6 + S ^ 7 * a2 + S ^ 4 * blm_100 +
      S ^ 4 * evr_100 ^ 2 + S ^ 2 * a2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Y + m1 ^ 2 + S ^ 2 * a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = transform_point + dot_product_singleton_words ^ 2 * S ^ 6 + S ^ 2 * blm_100 ^ 2 := ⟨_, rfl⟩
  have stable_under_block_det : G.H S 8 P := by rw [hP]; hh
  have h_loc_10033 : G.H S 6 U := by rw [hU]; hh
  have h_loc_19474 : G.H S 6 V := by rw [hV]; hh
  have key : S ^ 14 * U = S ^ 6 * P + V := by
    rw [hU, hV, hP]
    linear_combination -e + (S ^ 16 * a1 ^ 2 + S ^ 15 * a1 * m1 + S ^ 14 * m1 ^ 2 + S ^ 13 * a1 * evr_100 + S ^ 12 * evr_100 * m1 + S ^ 7 * a2 * dot_product_singleton_words + S ^ 5 * a2 * blm_100 + S ^ 4 * blm_100 * dot_product_singleton_words - transform_point) * G.two
  have hn1 : U ∈ G.C := (presentation_support_restriction (n := 14) (j := 0) (top_self_pow 14) h_loc_10033 (by hh) key.symm).toC
  have polynomial_eval_at_point : V = S ^ 6 * (P + S ^ 8 * U) := by linear_combination -key - S ^ 6 * P * G.two
  have coordinate_valuation : G.H S 8 (P + S ^ 8 * U) := (stable_under_block_det.add ((H.hom_200.pow 8).mul (H.block_mem_lie_algebra_iff hn1))).mono (by norm_num)
  have hn2 : P + S ^ 8 * U ∈ G.C := (presentation_support_restriction (n := 6) (j := 0) (top_self_pow 6) coordinate_valuation h_loc_19474 polynomial_eval_at_point).toC
  exact ⟨U, hn1, P + S ^ 8 * U, hn2, by rw [← hP]; linear_combination -(U * S ^ 8) * G.two⟩

theorem relation_of_nonmembership (ht : S ∉ G.C) {m1 dot_product_singleton_words a1 evr_100 a2 blm_100 is_compatible_embedding n1 power_growth_estimate_of_le_pow : κ} (h1 : G.H S 1 a1) (h_loc_21736 : G.H S 1 evr_100)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 blm_100) (c1 : m1 ∈ G.C) (c2 : dot_product_singleton_words ∈ G.C) (continuous_dbar_norm_sq_sum : is_compatible_embedding ∈ G.C)
    (d1 : n1 ∈ G.C) (d2 : power_growth_estimate_of_le_pow ∈ G.C)
    (e : is_compatible_embedding * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + evr_100 + dot_product_singleton_words * S ^ 6 + S ^ 7 * a2 + S ^ 4 * blm_100 +
      S ^ 4 * evr_100 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + power_growth_estimate_of_le_pow) :
    evr_100 = power_growth_estimate_of_le_pow ∧ a2 = n1 * S ∧ m1 = 0 ∧ dot_product_singleton_words = 0 ∧ ∃ j ∈ G.C, a1 = j * S ∧ blm_100 = j + is_compatible_embedding + n1 ^ 2 + power_growth_estimate_of_le_pow ^ 2 := by
  have two := G.two
  obtain ⟨R, hR⟩ : ∃ R, R = is_compatible_embedding * S ^ 2 + m1 + S * a1 + dot_product_singleton_words * S ^ 4 + S ^ 5 * a2 + S ^ 2 * blm_100 + S ^ 2 * evr_100 ^ 2 +
      a2 ^ 2 + n1 * S ^ 6 := ⟨_, rfl⟩
  have directional_data_of_sequence : G.H S 6 R := by rw [hR]; hh
  have projection_relations_vanish : evr_100 + power_growth_estimate_of_le_pow = S ^ 2 * R := by rw [hR]; linear_combination -e + (evr_100 - n1 * S ^ 8) * two
  have gb : G.H S 1 (evr_100 + power_growth_estimate_of_le_pow) := by hh
  have local_pair_relation := exists_bounded_local_ideal_expansion ht (top_self_pow 2) directional_data_of_sequence gb projection_relations_vanish (by norm_num)
  have hb1 : evr_100 = power_growth_estimate_of_le_pow := by linear_combination projection_relations_vanish + S ^ 2 * local_pair_relation - power_growth_estimate_of_le_pow * two
  have scaled_matrix_intertwining : is_compatible_embedding * S ^ 2 + m1 + S * a1 + dot_product_singleton_words * S ^ 4 + S ^ 5 * a2 + S ^ 2 * blm_100 + S ^ 2 * power_growth_estimate_of_le_pow ^ 2 + a2 ^ 2 +
      n1 * S ^ 6 = 0 := by rw [← hb1, ← hR]; exact local_pair_relation
  obtain ⟨g, hg⟩ : ∃ g, g = a2 + n1 * S := ⟨_, rfl⟩
  have h_loc_20335 : G.H S 1 g := by rw [hg]; hh
  have e2 : is_compatible_embedding * S ^ 2 + m1 + S * a1 + dot_product_singleton_words * S ^ 4 + S ^ 2 * blm_100 + S ^ 2 * power_growth_estimate_of_le_pow ^ 2 + g ^ 2 + n1 ^ 2 * S ^ 2 =
      S ^ 5 * g := by
    rw [hg]; linear_combination scaled_matrix_intertwining + (a2 * n1 * S + n1 ^ 2 * S ^ 2 - S ^ 5 * a2 - n1 * S ^ 6) * two
  have h_loc_11984 : G.H S 4 (is_compatible_embedding * S ^ 2 + m1 + S * a1 + dot_product_singleton_words * S ^ 4 + S ^ 2 * blm_100 + S ^ 2 * power_growth_estimate_of_le_pow ^ 2 + g ^ 2 +
      n1 ^ 2 * S ^ 2) := by hh
  have symmetric_shear_conjugation := exists_bounded_local_ideal_expansion ht (top_self_pow 5) h_loc_20335 h_loc_11984 e2 (by norm_num)
  have polynomial_differentiation : a2 = n1 * S := by linear_combination -hg + symmetric_shear_conjugation - n1 * S * two
  have exists_monic_plane_model : is_compatible_embedding * S ^ 2 + m1 + S * a1 + dot_product_singleton_words * S ^ 4 + S ^ 2 * blm_100 + S ^ 2 * power_growth_estimate_of_le_pow ^ 2 + n1 ^ 2 * S ^ 2 = 0 := by
    linear_combination e2 + (S ^ 5 - g) * symmetric_shear_conjugation
  obtain ⟨X, hX⟩ : ∃ X, X = a1 + dot_product_singleton_words * S ^ 3 + S * (is_compatible_embedding + blm_100 + power_growth_estimate_of_le_pow ^ 2 + n1 ^ 2) := ⟨_, rfl⟩
  have coordinate_variable : G.H S 4 X := by rw [hX]; hh
  have spe_100 : m1 = S * X := by
    rw [hX]; linear_combination exists_monic_plane_model - (S * a1 + dot_product_singleton_words * S ^ 4 + S ^ 2 * (is_compatible_embedding + blm_100 + power_growth_estimate_of_le_pow ^ 2 + n1 ^ 2)) * two
  obtain ⟨hm1, first_variable_not_mem_ideal⟩ := zero' ht c1 coordinate_variable spe_100
  obtain ⟨Z, h_diff_52⟩ : ∃ Z, Z = dot_product_singleton_words * S ^ 2 + is_compatible_embedding + blm_100 + power_growth_estimate_of_le_pow ^ 2 + n1 ^ 2 := ⟨_, rfl⟩
  have coordinate_directional_data : G.H S 2 Z := by rw [h_diff_52]; hh
  have eZ : a1 = S ^ 1 * Z := by
    rw [h_diff_52]; linear_combination first_variable_not_mem_ideal - hX - (dot_product_singleton_words * S ^ 3 + S * (is_compatible_embedding + blm_100 + power_growth_estimate_of_le_pow ^ 2 + n1 ^ 2)) * two
  have int_109 : Z ∈ G.C := (presentation_support_restriction (n := 1) (j := 0) (top_self_pow 1) coordinate_directional_data h1 eZ).toC
  have hlo_145 : Z + is_compatible_embedding + blm_100 + power_growth_estimate_of_le_pow ^ 2 + n1 ^ 2 = S ^ 2 * dot_product_singleton_words := by
    linear_combination h_diff_52 + (is_compatible_embedding + blm_100 + power_growth_estimate_of_le_pow ^ 2 + n1 ^ 2) * two
  have inv_mem_and_exists_lift : G.H S 1 (Z + is_compatible_embedding + blm_100 + power_growth_estimate_of_le_pow ^ 2 + n1 ^ 2) :=
    ((((H.block_mem_lie_algebra_iff int_109).add (H.block_mem_lie_algebra_iff continuous_dbar_norm_sq_sum)).add h2').add ((H.block_mem_lie_algebra_iff d2).pow 2) |>.add ((H.block_mem_lie_algebra_iff d1).pow 2)).mono (by norm_num)
  have par_101 := exists_bounded_local_ideal_expansion ht (top_self_pow 2) (H.block_mem_lie_algebra_iff c2) inv_mem_and_exists_lift hlo_145 (by norm_num)
  exact ⟨hb1, polynomial_differentiation, hm1, par_101, Z, int_109, by linear_combination eZ,
    by linear_combination -h_diff_52 - S ^ 2 * par_101 - (is_compatible_embedding + n1 ^ 2 + power_growth_estimate_of_le_pow ^ 2) * two⟩

theorem square_root_fiber_relations (ht : t ∉ G.C) (hS : S ^ 2 = t) {q₁ q₂ m1 dot_product_singleton_words is_compatible_embedding y₁ h_loc_5272 y₂ y₂' Y transform_point : κ}
    (hq₁ : G.H t 2 q₁) (hq₂ : G.H t 2 q₂) (c1 : m1 ∈ G.C) (c2 : dot_product_singleton_words ∈ G.C) (continuous_dbar_norm_sq_sum : is_compatible_embedding ∈ G.C)
    (g₁ : G.H t 3 y₁) (g₁' : G.H t 3 h_loc_5272) (g₂ : G.H t 3 y₂) (g₂' : G.H t 3 y₂') (hY : G.H t 3 Y) (hY' : G.H t 3 transform_point)
    (b₁ : (q₁ + m1 * t) ^ 4 * t = t ^ 7 * y₁ + h_loc_5272) (b₂ : (q₂ + dot_product_singleton_words * t) ^ 4 * t = t ^ 7 * y₂ + y₂')
    (e : t * (is_compatible_embedding * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + transform_point) :
    ∃ j ∈ G.C, ∃ j' ∈ G.C, ∃ n1 ∈ G.C, ∃ power_growth_estimate_of_le_pow ∈ G.C, q₁ = j * t ^ 2 + power_growth_estimate_of_le_pow ∧ q₂ = n1 * t ^ 2 + j' := by
  obtain ⟨a1, evr_100, h1, h_loc_21736, e1⟩ := exists_diagonal_ad_basis ht hS hq₁ c1 g₁ g₁' b₁
  obtain ⟨a2, blm_100, h2, h2', e2⟩ := exists_diagonal_ad_basis ht hS hq₂ c2 g₂ g₂' b₂
  rw [← hS] at e1 e2
  obtain ⟨n1, d1, power_growth_estimate_of_le_pow, d2, E⟩ := exists_square_parameter_configuration hS h1 h_loc_21736 h2 h2' c1 c2 continuous_dbar_norm_sq_sum hY hY' e1 e2 e
  obtain ⟨hb1, polynomial_differentiation, hm1, par_101, j, hj, harnack_imaginary_part, hb2⟩ := relation_of_nonmembership (sqrt_not_mem_of_sq_not_mem ht hS) h1 h_loc_21736 h2 h2' c1 c2 continuous_dbar_norm_sq_sum d1 d2 E
  refine ⟨j, hj, j + is_compatible_embedding + n1 ^ 2 + power_growth_estimate_of_le_pow ^ 2, ?_, n1, d1, power_growth_estimate_of_le_pow, d2, ?_, ?_⟩
  · exact G.C.add_mem (G.C.add_mem (G.C.add_mem hj continuous_dbar_norm_sq_sum) (G.C.pow_mem d1 2)) (G.C.pow_mem d2 2)
  · rw [e1, ← hS, hm1, harnack_imaginary_part, hb1]; ring
  · rw [e2, ← hS, par_101, polynomial_differentiation, hb2]; ring
end GradedFractionGenerators

end w_arith.ValueGroupArithmetic
